/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.RingHoms
public import TauCeti.NumberTheory.LocalField.Logarithm
public import TauCeti.NumberTheory.LocalField.RootsOfUnity.Basic
public import TauCeti.NumberTheory.LocalField.UnitFiltration.PadicModule
import Mathlib.Analysis.Normed.Algebra.Ultra
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Normed.Algebra.Logarithm.Ultrametric
import TauCeti.NumberTheory.LocalField.FiniteExtension.PadicNorm

/-!
# The logarithm on the principal units of a finite extension of `ℚ_[p]`

Let `K` be a finite extension of `ℚ_[p]`. The logarithm series converges on the principal units
`U(K,1) = 1 + 𝓂[K]` (`TauCeti.hasSum_log_of_mem_unitFiltration_one`). This file shows that it is
a continuous homomorphism `U(K,1) → K` from the multiplicative group to the additive group of
`K`, that it is `ℤ_[p]`-linear for the `ℤ_[p]`-module structure of the pro-`p` group `U(K,1)`
given by `p`-adic powers (`TauCeti.instModulePadicIntUnitFiltration`), and that its kernel is
the group `μ_{p^∞}(K)` of `p`-power roots of unity of `K`.

The product law `log (u * w) = log u + log w` holds on the whole of `U(K,1)`, not only on the deep
units where the logarithm is inverse to the exponential (`TauCeti.log_mul_of_mem_unitFiltration`).
It is read off from the product law on the open unit disc of a complete ultrametric normed field
(`NormedSpace.log_mul_of_norm_sub_one_lt_one`), applied to the `p`-adic norm of `K`
(`TauCeti.padicNormedField`), whose topology is definitionally that of `K`, so that the logarithm
is the same for the norm as for the valuation.

`ℤ_[p]`-linearity, `log (u ^ c) = c • log u` for `c ∈ ℤ_[p]`, follows from the case `c ∈ ℕ` by
continuity, the natural numbers being dense in `ℤ_[p]`.

The kernel is computed by passing to deep units. Every `p`-power root of unity is a principal
unit, its reduction being a `p`-power root of unity of the residue field of characteristic `p`,
hence `1`; and it has logarithm `0`, since `p ^ k * log ζ = log (ζ ^ p ^ k) = 0`. Conversely, if
`log u = 0`, a power `u ^ p ^ k` lies in a step `U(K,i)` with `e < (p - 1) * i`, `U(K,1)` being
pro-`p`, and the logarithm is injective there, so `u ^ p ^ k = 1`. For instance in `ℚ_2` the root
of unity `-1` is a principal unit with `log (-1) = 0`: the logarithm on `U(K,1)` need not be
injective.

## Main definitions

* `TauCeti.principalUnitLog`: the logarithm `U(K,1) → K`, as an additive homomorphism on the
  principal units written additively.

## Main results

* `TauCeti.log_mul_of_mem_unitFiltration_one`: `log (u * w) = log u + log w` on `U(K,1)`.
* `TauCeti.log_pow_of_mem_unitFiltration_one`: `log (u ^ n) = n * log u` on `U(K,1)`.
* `TauCeti.continuous_principalUnitLog`: the logarithm is continuous on `U(K,1)`.
* `TauCeti.principalUnitLog_padicInt_smul`: the logarithm is `ℤ_[p]`-linear on `U(K,1)`.
* `TauCeti.log_eq_zero_iff_mem_pPowerRootsOfUnity`: a principal unit has logarithm `0` exactly
  when it is a `p`-power root of unity.
* `TauCeti.ker_principalUnitLog`: the kernel of the logarithm on `U(K,1)` is `μ_{p^∞}(K)`.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter II, §5.
* N. Koblitz, *p-adic Numbers, p-adic Analysis, and Zeta-Functions*, 2nd ed., Chapter IV, §1.
-/

public section
noncomputable section

open Topology ValuativeRel IsNonarchimedeanLocalField NormedSpace

namespace TauCeti

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

variable (p : ℕ) [Fact p.Prime] [FinitePadicExtension K p]
include p

/-- **The logarithm is a homomorphism on principal units.** On a finite extension `K` of
`ℚ_[p]`, `log (u * w) = log u + log w` for all `u, w ∈ U(K,1)`. -/
theorem log_mul_of_mem_unitFiltration_one {u w : Kˣ} (hu : u ∈ unitFiltration K 1)
    (hw : w ∈ unitFiltration K 1) :
    log ((u : K) * w) = log (u : K) + log (w : K) := by
  let _ := padicNormedField K p
  let _ := padicNormedAlgebra K p
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  have : CompleteSpace K := FiniteDimensional.completeSpace ℚ_[p] K
  -- A principal unit lies in the open unit disc about `1` for the `p`-adic norm.
  have hdisc {x : Kˣ} (hx : x ∈ unitFiltration K 1) : ‖(x : K) - 1‖ < 1 := by
    rw [← norm_one (α := K), lt_iff_not_ge, padicNormedField_norm_le_norm_iff, not_le, map_one]
    rw [unitFiltration_one, ValuationSubring.mem_principalUnitGroup_iff,
      ← (Valuation.isEquiv_valuation_valuationSubring (valuation K)).lt_one_iff_lt_one] at hx
    simpa using hx
  exact log_mul_of_norm_sub_one_lt_one (hdisc hu) (hdisc hw)

/-- On a finite extension `K` of `ℚ_[p]`, `log (u ^ n) = n * log u` for every `u ∈ U(K,1)`. -/
theorem log_pow_of_mem_unitFiltration_one {u : Kˣ} (hu : u ∈ unitFiltration K 1) (n : ℕ) :
    log ((u : K) ^ n) = n * log (u : K) := by
  induction n with
  | zero => simp [log_one]
  | succ n ih =>
    rw [pow_succ, ← Units.val_pow_eq_pow_val,
      log_mul_of_mem_unitFiltration_one p (pow_mem hu n) hu, Units.val_pow_eq_pow_val, ih]
    push_cast
    ring

variable (K) in
/-- **The logarithm on the principal units** `U(K,1)` of a finite extension `K` of `ℚ_[p]`, written
additively, as an additive homomorphism to `K`. -/
def principalUnitLog : Additive (unitFiltration K 1) →+ K where
  toFun u := log ((u.toMul : Kˣ) : K)
  map_zero' := by simp [log_one]
  map_add' u w := by
    simpa using log_mul_of_mem_unitFiltration_one p u.toMul.property w.toMul.property

@[simp]
theorem principalUnitLog_apply (u : Additive (unitFiltration K 1)) :
    principalUnitLog K p u = log ((u.toMul : Kˣ) : K) := (rfl)

/-- The logarithm is continuous on the principal units. -/
theorem continuous_principalUnitLog : Continuous (principalUnitLog K p) :=
  (continuous_log_unitFiltration p le_rfl).comp continuous_toMul

/-- **The logarithm is `ℤ_[p]`-linear on the principal units**: `log (u ^ c) = c • log u` for
`c ∈ ℤ_[p]`, where `U(K,1)` is a `ℤ_[p]`-module through `p`-adic powers. -/
theorem principalUnitLog_padicInt_smul [CharP 𝓀[K] p] (c : ℤ_[p])
    (u : Additive (unitFiltration K 1)) :
    principalUnitLog K p (c • u) = (c : ℚ_[p]) • principalUnitLog K p u := by
  -- Both sides are continuous in `c` and agree on the dense set of natural numbers.
  refine congrFun (PadicInt.denseRange_natCast.equalizer (g := fun c ↦ principalUnitLog K p (c • u))
    (h := fun c : ℤ_[p] ↦ (c : ℚ_[p]) • principalUnitLog K p u) ?_ ?_ ?_) c
  · exact (continuous_principalUnitLog p).comp (continuous_id.smul continuous_const)
  · exact continuous_subtypeVal.smul continuous_const
  · ext n
    simp only [Function.comp_apply, Nat.cast_smul_eq_nsmul, map_nsmul, PadicInt.coe_natCast]

/-- **The kernel of the logarithm on principal units.** On a finite extension `K` of `ℚ_[p]`, a
principal unit has logarithm `0` exactly when it is a `p`-power root of unity. -/
theorem log_eq_zero_iff_mem_pPowerRootsOfUnity {u : Kˣ} (hu : u ∈ unitFiltration K 1) :
    log (u : K) = 0 ↔ u ∈ pPowerRootsOfUnity p K := by
  have := FinitePadicExtension.charZero K p
  have hp : ∀ k : ℕ, (p : K) ^ k ≠ 0 := fun k ↦ pow_ne_zero k (NeZero.ne (p : K))
  rw [mem_pPowerRootsOfUnity_iff]
  refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · -- Some `u ^ p ^ k` is deep, and the logarithm is injective on deep units.
    set i := absoluteRamificationIndex K p + 1
    have hi : absoluteRamificationIndex K p < (p - 1) * i := by
      have : 1 ≤ p - 1 := by have := (Fact.out : p.Prime).two_le; omega
      calc absoluteRamificationIndex K p < 1 * i := by simp [i]
        _ ≤ (p - 1) * i := Nat.mul_le_mul_right i this
    have := charP_residueField K p
    obtain ⟨k, hk⟩ := isPGroup_unitFiltration_succ_quotient_add_succ p 0 (i - 1)
      (QuotientGroup.mk ⟨u, hu⟩)
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf,
      Subgroup.coe_pow, zero_add, Nat.sub_add_cancel (Nat.succ_pos _)] at hk
    refine ⟨k, congrArg Subtype.val (log_unitFiltration_injective hi
      (a₁ := ⟨_, hk⟩) (a₂ := ⟨1, one_mem _⟩) ?_)⟩
    simp [Units.val_pow_eq_pow_val, log_pow_of_mem_unitFiltration_one p hu, h, log_one]
  · have h := log_pow_of_mem_unitFiltration_one p hu (p ^ k)
    rw [← Units.val_pow_eq_pow_val, hk, Units.val_one, log_one, eq_comm] at h
    push_cast at h
    exact (mul_eq_zero.mp h).resolve_left (hp k)

/-- The kernel of the logarithm on `U(K,1)` is the group of `p`-power roots of unity of `K`,
which lies in `U(K,1)` by `pPowerRootsOfUnity_le_unitFiltration_one`. -/
theorem ker_principalUnitLog :
    (principalUnitLog K p).ker =
      Subgroup.toAddSubgroup ((pPowerRootsOfUnity p K).subgroupOf (unitFiltration K 1)) := by
  ext u
  simp only [AddMonoidHom.mem_ker, principalUnitLog_apply, Additive.mem_toAddSubgroup,
    Subgroup.mem_subgroupOf]
  exact log_eq_zero_iff_mem_pPowerRootsOfUnity p u.toMul.property

end TauCeti
