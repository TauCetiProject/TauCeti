/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HigherColeman.Slope
public import TauCeti.NumberTheory.HigherColeman.SplitUnitary
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Dominance

/-!
# The small-slope region of `GL₂`

This file computes the small-slope region `TauCeti.plusSmallSlopeRegion` of higher Coleman theory
for `GL₂` and the weights `κ = (κ₀, κ₁)` with `κ₁ - κ₀ ≥ 2`, in the conventions of
`TauCeti.NumberTheory.HigherColeman.SplitUnitary`: the rational root pairing
`TauCeti.GeneralLinear.rationalRootPairing 1`, with the simple root `e₀ - e₁` and the Weyl
vector `ρ = (1/2, -1/2)`, on which the Weyl group `W = {1, s}` acts by permuting the coordinates.
The Levi subgroup `M` is the torus, so `W_M` is trivial and `w₀,M = 1`. Kostant's
representatives are `w_0 = 1`, the identity, of length `0`, and `w_1 = s`, the simple reflection,
of length `1`, which is the longest element of `W`.

A slope is a rational weight `λ`. Its slope along a cocharacter `μ` is the pairing `⟨λ, μ⟩`: the
cocharacter `(1, 1)` of the scalar matrices vanishes on the simple root and reads off the central
component of `λ`, and the cocharacter `(1, 0)`, `t ↦ diag(t, 1)`, is nonnegative on it. By
`TauCeti.GeneralLinear.rootConeLE_one_iff`, slopes are compared in cone dominance by comparing
these two pairings: `λ ≤ λ'` exactly when the central components agree and
`⟨λ, (1, 0)⟩ ≤ ⟨λ', (1, 0)⟩`.

On the stratum `w`, the small-slope region is bounded by `A_w = w⁻¹ w₀,M (κ + ρ) + ρ`, which is
`A_{w_0} = κ + 2ρ = (κ₀ + 1, κ₁ - 1)` and `A_{w_1} = s(κ + ρ) + ρ = (κ₁, κ₀)`. For
`κ₁ - κ₀ ≥ 2` the stratum compatible with `κ` is `w_0`
(`TauCeti.SplitUnitary.plusCompatibleStrata_one_of_two_le`), so `A_{w_1}` alone bounds the
region: `λ` lies in it exactly when `λ ≥ (κ₁, κ₀)` fails, that is, when a central component
`κ₀ + κ₁` forces `⟨λ, (1, 0)⟩ < κ₁`.

For `κ = (0, k)` with `k ≥ 2`, among the slopes of central component `k`, the slope `k` along
`(1, 0)` is excluded and the slope `k - 1` is admitted. For slopes shifted by `1`, as for an
operator renormalized by `p⁻¹`, the endpoint is `k - 1`; for `k = 2` the two endpoints are `2`
and `1`.

## Main results

* `TauCeti.SplitUnitary.inv_kostantRep_one_one_mul_leviLongestElement_smul_add_weylVector`:
  `A_{w_1} = (κ₁, κ₀)` for `κ = (κ₀, κ₁)`.
* `TauCeti.SplitUnitary.mem_plusSmallSlopeRegion_one_iff_not_rootConeLE`: for `κ₁ - κ₀ ≥ 2` the
  small-slope region of `κ` consists of the `λ` with `λ ≥ (κ₁, κ₀)` false, and
  `TauCeti.SplitUnitary.mem_plusSmallSlopeRegion_one_iff`: of the `λ` for which a central
  component `κ₀ + κ₁` forces `⟨λ, (1, 0)⟩ < κ₁`.
* `TauCeti.SplitUnitary.mem_plusSmallSlopeRegion_one_zero_iff`: for `κ = (0, k)` with `k ≥ 2`, a
  central component `k` forces `⟨λ, (1, 0)⟩ < k`.
* `TauCeti.SplitUnitary.integralWeight_notMem_plusSmallSlopeRegion_one`,
  `TauCeti.SplitUnitary.integralWeight_sub_one_mem_plusSmallSlopeRegion_one`: the weight
  `(k, 0)` of slope `k` is excluded, and the weight `(k - 1, 1)` of slope `k - 1` is admitted.
* `TauCeti.SplitUnitary.mem_plusSmallSlopeRegion_one_zero_iff_sub_one`: for slopes shifted by `1`
  the endpoint is `k - 1`, and `TauCeti.SplitUnitary.mem_plusSmallSlopeRegion_one_zero_two_iff`,
  `TauCeti.SplitUnitary.mem_plusSmallSlopeRegion_one_zero_two_iff_sub_one`: for `k = 2` the
  endpoints are `2` and `1`.

## References

* G. Boxer and V. Pilloni, *Higher Coleman theory*, §5.9 and §5.14.2.
-/

public section

open RootPairing
open scoped TensorProduct

namespace TauCeti.SplitUnitary

open TauCeti.GeneralLinear TauCeti.GeneralLinear.MaximalParabolic

universe u

/-- **Kostant's representative `w_1` of `GL₂` is the simple reflection**, the transposition of the
two coordinates, which is the longest element of the Weyl group. -/
theorem rationalWeylGroupEquiv_kostantRep_one_one :
    rationalWeylGroupEquiv.{u} 1 (kostantRep 1 1) = Equiv.swap 0 1 := by
  rw [rationalWeylGroupEquiv_kostantRep]
  decide

/-- **The bound of the stratum `w_1` for `GL₂`**: for `κ = (κ₀, κ₁)`, with `w_1` the simple
reflection and `w₀,M = 1`, the weight `A_{w_1} = w_1⁻¹ w₀,M (κ + ρ) + ρ` is `(κ₁, κ₀)`. -/
theorem inv_kostantRep_one_one_mul_leviLongestElement_smul_add_weylVector (x : Fin 2 → ℤ) :
    ((kostantRep.{u} 1 1)⁻¹ * leviLongestElement 1) •
        (integralWeight x + weylVector _ (rationalRootBase 1)) +
          weylVector _ (rationalRootBase 1) =
      integralWeight ![x 1, x 0] := by
  -- `w_1⁻¹ (κ + ρ) + ρ = w_1⁻¹ κ + (w_1⁻¹ ρ + ρ)`, a sum of two integral weights,
  rw [leviLongestElement_one, mul_one, smul_add, add_assoc, smul_weylVector_add_weylVector,
    smul_integralWeight, ← map_add]
  -- and `w_1⁻¹ = w_1` transposes the two coordinates.
  rw [map_inv, rationalWeylGroupEquiv_kostantRep_one_one, Equiv.swap_inv, Equiv.symm_swap]
  congr 1
  funext a
  fin_cases a <;> simp [Equiv.swap_apply_left, Equiv.swap_apply_right]

/-- **The small-slope region of a weight `κ = (κ₀, κ₁)` of `GL₂` with `κ₁ - κ₀ ≥ 2`**: as the
stratum `w_0 = 1` is compatible with `κ`, the region is bounded by the stratum `w_1`, the simple
reflection, alone, and consists of the slopes `λ` for which `λ ≥ A_{w_1} = (κ₁, κ₀)` fails. -/
theorem mem_plusSmallSlopeRegion_one_iff_not_rootConeLE {x : Fin 2 → ℤ} (hx : 2 ≤ x 1 - x 0)
    (s : ℚ ⊗[ℤ] (ULift.{u} (Fin 2) →₀ ℤ)) :
    s ∈ plusSmallSlopeRegion _ (rationalRootBase.{u} 1) (leviSupport 1) (leviLongestElement 1)
        (integralWeight x) ↔
      ¬ (rationalRootPairing.{u} 1).rootConeLE (rationalRootBase 1)
        (integralWeight ![x 1, x 0]) s := by
  have hA := inv_kostantRep_one_one_mul_leviLongestElement_smul_add_weylVector.{u} x
  rw [mem_plusSmallSlopeRegion, plusCompatibleStrata_one_of_two_le hx]
  refine ⟨fun hs ↦ ?_, fun hs w hw hwC ↦ ?_⟩
  · -- The stratum `w_1` is not compatible with `κ`, and its bound is `(κ₁, κ₀)`.
    rw [← hA]
    exact hs _ ((isMinimalCosetRep_inv_iff _).2 ⟨1, rfl⟩) (kostantRep_injective.ne (by decide))
  · -- The strata are `w_0` and `w_1`, and `w_0` is compatible with `κ`.
    obtain ⟨r, rfl⟩ := (isMinimalCosetRep_inv_iff w).1 hw
    rw [Set.mem_singleton_iff] at hwC
    fin_cases r
    · exact absurd rfl hwC
    · -- After `fin_cases`, `r` is the literal `⟨1, _⟩`, which is `1`.
      exact hA ▸ hs

/-- **The small-slope region of a weight `κ = (κ₀, κ₁)` of `GL₂` with `κ₁ - κ₀ ≥ 2`, in terms of
slopes**: a slope `λ` lies in it exactly when, if its central component `⟨λ, (1, 1)⟩` is
`κ₀ + κ₁`, that of `A_{w_1} = (κ₁, κ₀)`, then its slope `⟨λ, (1, 0)⟩` along `t ↦ diag(t, 1)` is
less than `κ₁`, that of `A_{w_1}`. -/
theorem mem_plusSmallSlopeRegion_one_iff {x : Fin 2 → ℤ} (hx : 2 ≤ x 1 - x 0)
    (s : ℚ ⊗[ℤ] (ULift.{u} (Fin 2) →₀ ℤ)) :
    s ∈ plusSmallSlopeRegion _ (rationalRootBase.{u} 1) (leviSupport 1) (leviLongestElement 1)
        (integralWeight x) ↔
      ((rationalRootPairing.{u} 1).toLinearMap s (1 ⊗ₜ 1) = x 0 + x 1 →
        (rationalRootPairing.{u} 1).toLinearMap s (1 ⊗ₜ Pi.single (ULift.up 0) 1) < x 1) := by
  rw [mem_plusSmallSlopeRegion_one_iff_not_rootConeLE hx, rootConeLE_one_iff,
    toLinearMap_integralWeight_one_tmul_one, toLinearMap_integralWeight_one_tmul_single_zero,
    not_and, not_le]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [add_comm (x 1 : ℚ)]
  exact imp_congr_left eq_comm

/-- **The small-slope region of `κ = (0, k)` for `GL₂` in terms of slopes**, for `k ≥ 2`: a slope
`λ` lies in it exactly when, if its central component `⟨λ, (1, 1)⟩` is `k`, then its slope
`⟨λ, (1, 0)⟩` along `t ↦ diag(t, 1)` is less than `k`. -/
theorem mem_plusSmallSlopeRegion_one_zero_iff {k : ℤ} (hk : 2 ≤ k)
    (s : ℚ ⊗[ℤ] (ULift.{u} (Fin 2) →₀ ℤ)) :
    s ∈ plusSmallSlopeRegion _ (rationalRootBase.{u} 1) (leviSupport 1) (leviLongestElement 1)
        (integralWeight ![0, k]) ↔
      ((rationalRootPairing.{u} 1).toLinearMap s (1 ⊗ₜ 1) = k →
        (rationalRootPairing.{u} 1).toLinearMap s (1 ⊗ₜ Pi.single (ULift.up 0) 1) < k) := by
  have h := mem_plusSmallSlopeRegion_one_iff.{u} (x := ![0, k]) (by simpa using hk) s
  simpa only [Matrix.cons_val_one, Matrix.cons_val_zero, Int.cast_zero, zero_add] using h

/-- **The small-slope region of `κ = (0, k)` for slopes shifted by `1`**, as for an operator
renormalized by `p⁻¹`: for `k ≥ 2`, a slope `λ` lies in it exactly when, if its central component
is `k`, then `⟨λ, (1, 0)⟩ - 1 < k - 1`. The endpoint is `k - 1`. -/
theorem mem_plusSmallSlopeRegion_one_zero_iff_sub_one {k : ℤ} (hk : 2 ≤ k)
    (s : ℚ ⊗[ℤ] (ULift.{u} (Fin 2) →₀ ℤ)) :
    s ∈ plusSmallSlopeRegion _ (rationalRootBase.{u} 1) (leviSupport 1) (leviLongestElement 1)
        (integralWeight ![0, k]) ↔
      ((rationalRootPairing.{u} 1).toLinearMap s (1 ⊗ₜ 1) = k →
        (rationalRootPairing.{u} 1).toLinearMap s (1 ⊗ₜ Pi.single (ULift.up 0) 1) - 1 <
          k - 1) := by
  rw [mem_plusSmallSlopeRegion_one_zero_iff hk, sub_lt_sub_iff_right]

/-- **The slope `k` is excluded**: for `k ≥ 2`, the weight `(k, 0)`, of central component `k` and of
slope `k` along `(1, 0)`, is not in the small-slope region of `κ = (0, k)`, being the bound
`A_{w_1}` itself. -/
theorem integralWeight_notMem_plusSmallSlopeRegion_one {k : ℤ} (hk : 2 ≤ k) :
    integralWeight ![k, 0] ∉ plusSmallSlopeRegion _ (rationalRootBase.{u} 1) (leviSupport 1)
      (leviLongestElement 1) (integralWeight ![0, k]) := by
  rw [mem_plusSmallSlopeRegion_one_iff_not_rootConeLE (x := ![0, k]) (by simpa using hk),
    not_not]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  exact rootConeLE_refl _ _ _

/-- **The slope `k - 1` is admitted**: for `k ≥ 2`, the weight `(k - 1, 1)`, of central component
`k` and of slope `k - 1` along `(1, 0)`, lies in the small-slope region of `κ = (0, k)`. -/
theorem integralWeight_sub_one_mem_plusSmallSlopeRegion_one {k : ℤ} (hk : 2 ≤ k) :
    integralWeight ![k - 1, 1] ∈ plusSmallSlopeRegion _ (rationalRootBase.{u} 1) (leviSupport 1)
      (leviLongestElement 1) (integralWeight ![0, k]) := by
  rw [mem_plusSmallSlopeRegion_one_zero_iff hk, toLinearMap_integralWeight_one_tmul_one,
    toLinearMap_integralWeight_one_tmul_single_zero]
  norm_num

/-- **The small-slope region of `κ = (0, 2)`**: a slope `λ` of central component `2` lies in it
exactly when `⟨λ, (1, 0)⟩ < 2`. -/
theorem mem_plusSmallSlopeRegion_one_zero_two_iff (s : ℚ ⊗[ℤ] (ULift.{u} (Fin 2) →₀ ℤ)) :
    s ∈ plusSmallSlopeRegion _ (rationalRootBase.{u} 1) (leviSupport 1) (leviLongestElement 1)
        (integralWeight ![0, 2]) ↔
      ((rationalRootPairing.{u} 1).toLinearMap s (1 ⊗ₜ 1) = 2 →
        (rationalRootPairing.{u} 1).toLinearMap s (1 ⊗ₜ Pi.single (ULift.up 0) 1) < 2) := by
  simpa only [Int.cast_ofNat] using mem_plusSmallSlopeRegion_one_zero_iff (k := 2) le_rfl s

/-- **The small-slope region of `κ = (0, 2)` for slopes shifted by `1`**, as for an operator
renormalized by `p⁻¹`: a slope `λ` of central component `2` lies in it exactly when
`⟨λ, (1, 0)⟩ - 1 < 1`. The endpoint is `1`. -/
theorem mem_plusSmallSlopeRegion_one_zero_two_iff_sub_one
    (s : ℚ ⊗[ℤ] (ULift.{u} (Fin 2) →₀ ℤ)) :
    s ∈ plusSmallSlopeRegion _ (rationalRootBase.{u} 1) (leviSupport 1) (leviLongestElement 1)
        (integralWeight ![0, 2]) ↔
      ((rationalRootPairing.{u} 1).toLinearMap s (1 ⊗ₜ 1) = 2 →
        (rationalRootPairing.{u} 1).toLinearMap s (1 ⊗ₜ Pi.single (ULift.up 0) 1) - 1 < 1) := by
  have h := mem_plusSmallSlopeRegion_one_zero_iff_sub_one (k := 2) le_rfl s
  rwa [Int.cast_ofNat, show (2 : ℚ) - 1 = 1 by norm_num] at h

end TauCeti.SplitUnitary
