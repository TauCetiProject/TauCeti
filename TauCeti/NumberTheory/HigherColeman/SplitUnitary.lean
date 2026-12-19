/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.MaximalParabolic
public import TauCeti.NumberTheory.HigherColeman.BundleWeight

/-!
# The weight dictionary of split `U(n, 1)`

At a prime that splits in its imaginary quadratic field, the unitary group of signature `(n, 1)`
becomes `GL_(n+1)`, and the Levi subgroup of its Hodge parabolic is `M = GL_n × GL_1`, whose simple
roots are the simple roots `e_k - e_(k+1)` of `GL_(n+1)` but the last one. This file works out the
weights of higher Coleman theory for this datum, in the rational root pairing
`TauCeti.GeneralLinear.rationalRootPairing n`, where the Weyl group acts by permuting coordinates,
`(w x)_a = x_(w⁻¹ a)`.

* The minimal elements of the cosets `W_M w` are the `n + 1` permutations `w_r`, `r = 0, …, n`,
  of length `r` (`TauCeti.GeneralLinear.MaximalParabolic.kostantRep`).
* For a dominant weight `ν`, the bundle weight `κ_r = -w₀,M w_r (ν + ρ) - ρ` is dominant for `M`,
  and `w_r`, of length `r`, is the only stratum compatible with it, `C_{κ_r}⁺ = {w_r}`. For
  integral `ν` it is integral, although `ρ = (n/2, n/2 - 1, …, -n/2)` need not be.
* Serre duality exchanges `κ_r(ν)` and `κ_(n-r)(-w₀ ν)`.

These are statements about weights and Weyl groups only: the cohomology of the strata, and with
it the slope bounds and the Serre duality of cohomology, needs the geometry of the Shimura variety
and is not treated here. The file ends with examples for `GL₂` and for `GL₃` with `ν = (4, 2, 0)`,
including the two conventions for the action of the Weyl group, and with the compatible strata of
the integral weights `κ = (κ₀, κ₁)` of `GL₂` with `κ₁ - κ₀ ≠ 1`.

## Main results

* `TauCeti.GeneralLinear.stratumBundleWeight_integralWeight`: the bundle weights of `GL_(n+1)`
  take integral weights to integral weights.
* `TauCeti.SplitUnitary.stratumBundleWeight_kostantRep_integralWeight`: `κ_r` in coordinates.
* `TauCeti.SplitUnitary.coroot'_stratumBundleWeight_kostantRep_nonneg`: `κ_r` is dominant for
  `M`.
* `TauCeti.SplitUnitary.plusCompatibleStrata_stratumBundleWeight_kostantRep`:
  `C_{κ_r}⁺ = {w_r}`.
* `TauCeti.SplitUnitary.serreDualWeight_stratumBundleWeight_kostantRep`:
  `κ_r(ν)^∨ = κ_(n-r)(-w₀ ν)`.
* `TauCeti.SplitUnitary.plusCompatibleStrata_one_of_two_le`,
  `TauCeti.SplitUnitary.plusCompatibleStrata_one_of_le_zero`: the compatible stratum of an
  integral weight of `GL₂`.

## References

* G. Boxer and V. Pilloni, *Higher Coleman theory*, §1.1.
-/

public section

open RootPairing
open scoped TensorProduct

universe u

namespace TauCeti.GeneralLinear

variable {n : ℕ}

/-- **Bundle weights of integral weights are integral** for `GL_(n+1)`: the coordinate of
`κ_w(x) = -w₀ w (x + ρ) - ρ` at `a` is `b + a - n - x_b`, for `b = σ⁻¹ a` and `σ` the permutation
of `w₀ w`. -/
theorem stratumBundleWeight_integralWeight (w₀ w : (rationalRootPairing.{u} n).weylGroup)
    (x : Fin (n + 1) → ℤ) :
    stratumBundleWeight _ (rationalRootBase n) w₀ w (integralWeight x) =
      integralWeight fun a ↦ ((rationalWeylGroupEquiv n (w₀ * w)).symm a : ℕ) + (a : ℕ) -
        (n : ℤ) - x ((rationalWeylGroupEquiv n (w₀ * w)).symm a) := by
  have h (u : (rationalRootPairing.{u} n).weylGroup)
      (ν v : ℚ ⊗[ℤ] (ULift.{u} (Fin (n + 1)) →₀ ℤ)) :
      -(u • (ν + v)) - v = -(u • ν) - (u • v + v) := by
    rw [smul_add]
    abel
  rw [stratumBundleWeight_def, h, smul_integralWeight, smul_weylVector_add_weylVector, ← map_neg,
    ← map_sub]
  congr 1
  funext a
  simp only [Pi.sub_apply, Pi.neg_apply]
  ring

end TauCeti.GeneralLinear

open TauCeti.GeneralLinear TauCeti.GeneralLinear.MaximalParabolic

namespace TauCeti.SplitUnitary

variable {n : ℕ}

/-! ### The bundle weights -/

/-- **The weights `κ_r` in coordinates.** For an integral weight `x`, `κ_r(x)` is integral: its
coordinate at `k < n` is `-x_(n-k)` for `k < r` and `-x_(n-1-k) - 1` for `k ≥ r`, and its last
coordinate is `n - r - x_(n-r)`. -/
theorem stratumBundleWeight_kostantRep_integralWeight (r : Fin (n + 1)) (x : Fin (n + 1) → ℤ) :
    stratumBundleWeight _ (rationalRootBase.{u} n) (leviLongestElement n) (kostantRep n r)
        (integralWeight x) =
      integralWeight (Fin.snoc (fun k : Fin n ↦ if k.castSucc < r then -x k.rev.succ
        else -x k.rev.castSucc - 1) ((r.rev : ℕ) - x r.rev)) := by
  rw [stratumBundleWeight_integralWeight]
  congr 1
  funext a
  rw [map_mul, Equiv.Perm.mul_def, Equiv.symm_trans_apply,
    rationalWeylGroupEquiv_leviLongestElement_symm]
  induction a using Fin.lastCases with
  | last =>
    rw [rationalWeylGroupEquiv_leviLongestElement_last, rationalWeylGroupEquiv_kostantRep_symm_last,
      Fin.snoc_last, Fin.val_last]
    ring
  | cast k =>
    have hk := k.isLt
    rw [rationalWeylGroupEquiv_leviLongestElement_castSucc,
      rationalWeylGroupEquiv_kostantRep_symm_castSucc, Fin.snoc_castSucc, ← Fin.rev_succAbove]
    split_ifs with h
    · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.rev_castSucc]
      simp only [Fin.val_succ, Fin.val_rev, Fin.val_castSucc]
      omega
    · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp h), Fin.rev_succ]
      simp only [Fin.val_castSucc, Fin.val_rev]
      omega

/-- **`κ_r(ν)` is dominant for `M = GL_n × GL_1`** when `ν` is dominant. -/
theorem coroot'_stratumBundleWeight_kostantRep_nonneg (r : Fin (n + 1))
    {ν : ℚ ⊗[ℤ] (ULift.{u} (Fin (n + 1)) →₀ ℤ)}
    (hν : ν ∈ dominantChamber (rationalRootPairing.{u} n) (rationalRootBase n))
    {j : (rationalRootBase.{u} n).support} (hj : j ∈ leviSupport n) :
    0 ≤ (rationalRootPairing.{u} n).coroot' j
      (stratumBundleWeight _ (rationalRootBase n) (leviLongestElement n) (kostantRep n r) ν) :=
  coroot'_stratumBundleWeight_nonneg (leviLongestElement_mem_parabolic n)
    length_le_length_leviLongestElement (isMinimalCosetRep_kostantRep_inv r) hν hj

/-- **`w_r` is the only stratum compatible with `κ_r(ν)`**: `C_{κ_r(ν)}⁺ = {w_r}` when `ν + ρ` is
strictly dominant, for instance for a dominant `ν`. This stratum has length `ℓ(w_r) = r`
(`TauCeti.GeneralLinear.MaximalParabolic.length_kostantRep`). -/
theorem plusCompatibleStrata_stratumBundleWeight_kostantRep (r : Fin (n + 1))
    {ν : ℚ ⊗[ℤ] (ULift.{u} (Fin (n + 1)) →₀ ℤ)}
    (hν : ν + weylVector _ (rationalRootBase n) ∈
      openDominantChamber (rationalRootPairing.{u} n) (rationalRootBase n)) :
    plusCompatibleStrata _ (rationalRootBase n) (leviSupport n) (leviLongestElement n)
        (stratumBundleWeight _ (rationalRootBase n) (leviLongestElement n) (kostantRep n r) ν) =
      {kostantRep n r} :=
  plusCompatibleStrata_stratumBundleWeight (leviLongestElement_mul_self n)
    (isMinimalCosetRep_kostantRep_inv r) hν

/-- **Serre duality exchanges `r` and `n - r`**: `κ_r(ν)^∨ = κ_(n-r)(-w₀ ν)`. -/
theorem serreDualWeight_stratumBundleWeight_kostantRep (r : Fin (n + 1))
    (ν : ℚ ⊗[ℤ] (ULift.{u} (Fin (n + 1)) →₀ ℤ)) :
    serreDualWeight _ (rationalRootBase n) (leviSupport n) (leviLongestElement n)
        (stratumBundleWeight _ (rationalRootBase n) (leviLongestElement n) (kostantRep n r) ν) =
      stratumBundleWeight _ (rationalRootBase n) (leviLongestElement n) (kostantRep n r.rev)
        (-(longestElement _ (rationalRootBase n) • ν)) := by
  rw [serreDualWeight_stratumBundleWeight (leviLongestElement_mem_parabolic n)
      length_le_length_leviLongestElement,
    ← leviLongestElement_mul_kostantRep_mul_longestElement,
    stratumBundleWeight_mul_mul_longestElement (leviLongestElement_mul_self n)]

/-! ### Examples for `GL₂` -/

/-- For `GL₂` the Weyl vector is `ρ = (1/2, -1/2)`. -/
theorem weylVector_rationalRootBase_one :
    weylVector (rationalRootPairing.{u} 1) (rationalRootBase 1) =
      (2⁻¹ : ℚ) • integralWeight ![1, -1] := by
  rw [weylVector_rationalRootBase]
  congr 2
  funext a
  fin_cases a <;> decide

/-- For `GL₂` the Levi subgroup `M` is the torus: it has no simple roots. -/
theorem leviSupport_one : leviSupport.{u} 1 = ∅ := by
  ext j
  obtain ⟨k, rfl⟩ := (rationalSupportEquiv.{u} 1).symm.surjective j
  rw [rationalSupportEquiv_symm_mem_leviSupport_iff, Set.mem_empty_iff_false, iff_false, not_not]
  fin_cases k
  rfl

/-- For `GL₂` the Weyl group `W_M` of `M` is trivial. -/
theorem parabolic_leviSupport_one :
    (weylCoxeterSystem _ (rationalRootBase.{u} 1)).parabolic (leviSupport 1) = ⊥ := by
  rw [leviSupport_one, CoxeterSystem.parabolic_empty]

/-- For `GL₂`, `w₀,M = 1`. -/
theorem leviLongestElement_one : leviLongestElement.{u} 1 = 1 := by
  have h := leviLongestElement_mem_parabolic.{u} 1
  rwa [parabolic_leviSupport_one, Subgroup.mem_bot] at h

/-- For `GL₂` and `ν = (2, 0)`, `κ_0 = -(5/2, -1/2) - ρ = (-3, 1)` and
`κ_1 = -(-1/2, 5/2) - ρ = (0, -2)`, on the strata of lengths `ℓ(w_0) = 0` and `ℓ(w_1) = 1`. -/
theorem stratumBundleWeight_kostantRep_one :
    stratumBundleWeight _ (rationalRootBase.{u} 1) (leviLongestElement 1) (kostantRep 1 0)
        (integralWeight ![2, 0]) = integralWeight ![-3, 1] ∧
      stratumBundleWeight _ (rationalRootBase.{u} 1) (leviLongestElement 1) (kostantRep 1 1)
        (integralWeight ![2, 0]) = integralWeight ![0, -2] := by
  simp only [stratumBundleWeight_kostantRep_integralWeight]
  constructor <;> congr 1 <;> funext a <;> fin_cases a <;> decide

/-- The torus weights of the two bundle weights for `GL₂` and `ν = (2, 0)` are both `ν`:
`ν_(w_0)(κ_0) = -(-5/2, 1/2) - ρ` and `ν_(w_1)(κ_1) = -w_1⁻¹ (1/2, -5/2) - ρ`. -/
theorem stratumTorusWeight_kostantRep_one :
    stratumTorusWeight _ (rationalRootBase.{u} 1) (leviLongestElement 1) (kostantRep 1 0)
        (integralWeight ![-3, 1]) = integralWeight ![2, 0] ∧
      stratumTorusWeight _ (rationalRootBase.{u} 1) (leviLongestElement 1) (kostantRep 1 1)
        (integralWeight ![0, -2]) = integralWeight ![2, 0] := by
  obtain ⟨h₀, h₁⟩ := stratumBundleWeight_kostantRep_one.{u}
  rw [← h₀, ← h₁]
  exact ⟨stratumTorusWeight_stratumBundleWeight (leviLongestElement_mul_self 1) _,
    stratumTorusWeight_stratumBundleWeight (leviLongestElement_mul_self 1) _⟩

/-! ### Examples for `GL₃` -/

/-- For `GL₃` the Weyl vector is `ρ = (1, 0, -1)`, so that `ν + ρ = (5, 2, -1)` for
`ν = (4, 2, 0)`. -/
theorem weylVector_rationalRootBase_two :
    weylVector (rationalRootPairing.{u} 2) (rationalRootBase 2) = integralWeight ![1, 0, -1] := by
  rw [weylVector_rationalRootBase, inv_smul_eq_iff₀ two_ne_zero, ofNat_smul_eq_nsmul,
    ← map_nsmul]
  congr 1
  funext a
  fin_cases a <;> decide

/-- For `GL₃` and `ν = (4, 2, 0)`, the weights `κ_0`, `κ_1`, `κ_2` are `(-3, -5, 2)`,
`(0, -5, -1)` and `(0, -2, -4)`, on the strata of lengths `0`, `1` and `2`. -/
theorem stratumBundleWeight_kostantRep_two :
    stratumBundleWeight _ (rationalRootBase.{u} 2) (leviLongestElement 2) (kostantRep 2 0)
        (integralWeight ![4, 2, 0]) = integralWeight ![-3, -5, 2] ∧
      stratumBundleWeight _ (rationalRootBase.{u} 2) (leviLongestElement 2) (kostantRep 2 1)
        (integralWeight ![4, 2, 0]) = integralWeight ![0, -5, -1] ∧
      stratumBundleWeight _ (rationalRootBase.{u} 2) (leviLongestElement 2) (kostantRep 2 2)
        (integralWeight ![4, 2, 0]) = integralWeight ![0, -2, -4] := by
  simp only [stratumBundleWeight_kostantRep_integralWeight]
  refine ⟨?_, ?_, ?_⟩ <;> congr 1 <;> funext a <;> fin_cases a <;> decide

/-- For `GL₃`, `w_2` has one-line notation `(3, 1, 2)`: it sends the coordinates `0, 1, 2` to
`2, 0, 1`. -/
theorem rationalWeylGroupEquiv_kostantRep_two_two :
    ⇑(rationalWeylGroupEquiv.{u} 2 (kostantRep 2 2)) = ![2, 0, 1] := by
  rw [rationalWeylGroupEquiv_kostantRep]
  decide

/-- For the action `(w x)_a = x_(w⁻¹ a)`, `w_2` sends `ν + ρ = (5, 2, -1)` to `(2, -1, 5)`, for
`ν = (4, 2, 0)`. -/
theorem kostantRep_two_two_smul_integralWeight :
    kostantRep.{u} 2 2 • integralWeight ![5, 2, -1] = integralWeight ![2, -1, 5] := by
  rw [kostantRep_smul_integralWeight]
  congr 1
  funext a
  fin_cases a <;> decide

/-- The other action, `(w x)_a = x_(w a)`, is the action of `w⁻¹`: it sends `ν + ρ = (5, 2, -1)`
by `w_2⁻¹` to `(-1, 5, 2)`. -/
theorem inv_kostantRep_two_two_smul_integralWeight :
    (kostantRep.{u} 2 2)⁻¹ • integralWeight ![5, 2, -1] = integralWeight ![-1, 5, 2] := by
  rw [inv_smul_eq_iff, kostantRep_smul_integralWeight]
  congr 1
  funext a
  fin_cases a <;> decide

/-- With the other action, `ν = (4, 2, 0)` gives the weight
`-w₀,M w_2⁻¹ (ν + ρ) - ρ = (-6, 1, -1)`. -/
theorem stratumBundleWeight_inv_kostantRep_two_two :
    stratumBundleWeight _ (rationalRootBase.{u} 2) (leviLongestElement 2) (kostantRep 2 2)⁻¹
      (integralWeight ![4, 2, 0]) = integralWeight ![-6, 1, -1] := by
  have hνρ : (![4, 2, 0] + ![1, 0, -1] : Fin 3 → ℤ) = ![5, 2, -1] := by decide
  rw [stratumBundleWeight_def, mul_smul, weylVector_rationalRootBase_two, ← map_add, hνρ,
    inv_kostantRep_two_two_smul_integralWeight, leviLongestElement_smul_integralWeight, ← map_neg,
    ← map_sub]
  congr 1
  funext a
  fin_cases a <;> decide

/-- The weight `(-6, 1, -1)` of the other action is not dominant for `M`, since `-6 < 1`, unlike
`κ_2 = (0, -2, -4)` (`TauCeti.SplitUnitary.coroot'_stratumBundleWeight_kostantRep_nonneg`). -/
theorem exists_coroot'_stratumBundleWeight_inv_kostantRep_two_two_neg :
    ∃ j ∈ leviSupport.{u} 2, (rationalRootPairing.{u} 2).coroot' j
      (stratumBundleWeight _ (rationalRootBase 2) (leviLongestElement 2) (kostantRep 2 2)⁻¹
        (integralWeight ![4, 2, 0])) < 0 := by
  refine ⟨(rationalSupportEquiv.{u} 2).symm 0,
    (rationalSupportEquiv_symm_mem_leviSupport_iff 0).mpr (by decide), ?_⟩
  rw [stratumBundleWeight_inv_kostantRep_two_two, coroot'_rationalSupportEquiv_symm_integralWeight]
  norm_num

/-- For `GL₃`, `w_1` is an involution. -/
theorem kostantRep_two_one_mul_self : kostantRep.{u} 2 1 * kostantRep 2 1 = 1 := by
  apply (rationalWeylGroupEquiv.{u} 2).injective
  rw [map_mul, rationalWeylGroupEquiv_kostantRep, map_one]
  decide

/-- For both actions, `w_1` sends `ν + ρ = (5, 2, -1)` to `(5, -1, 2)`: the two actions agree on
the involution `w_1`. -/
theorem kostantRep_two_one_smul_integralWeight :
    kostantRep.{u} 2 1 • integralWeight ![5, 2, -1] = integralWeight ![5, -1, 2] ∧
      (kostantRep.{u} 2 1)⁻¹ • integralWeight ![5, 2, -1] = integralWeight ![5, -1, 2] := by
  have h : kostantRep.{u} 2 1 • integralWeight ![5, 2, -1] = integralWeight ![5, -1, 2] := by
    rw [kostantRep_smul_integralWeight]
    congr 1
    funext a
    fin_cases a <;> decide
  rw [inv_eq_of_mul_eq_one_right kostantRep_two_one_mul_self]
  exact ⟨h, h⟩

/-- For `GL₃`, `2ρ_nc = (1, 1, -2)`. -/
theorem twoParabolicWeylVector_leviSupport_two :
    twoParabolicWeylVector (rationalRootPairing.{u} 2) (rationalRootBase 2) (leviSupport 2) =
      integralWeight ![1, 1, -2] := by
  rw [twoParabolicWeylVector_leviSupport]
  congr 1
  funext a
  fin_cases a <;> decide

/-- For `GL₃` and `ν = (4, 2, 0)`, `-w₀ ν = (0, -2, -4)`. -/
theorem neg_longestElement_smul_integralWeight_two :
    -(longestElement (rationalRootPairing.{u} 2) (rationalRootBase 2) •
      integralWeight ![4, 2, 0]) = integralWeight ![0, -2, -4] := by
  rw [longestElement_smul_integralWeight, ← map_neg]
  congr 1
  funext a
  fin_cases a <;> decide

/-- **Serre duality for `GL₃`**: for `ν = (4, 2, 0)`, `κ_0^∨ = -w₀,M κ_0 - 2ρ_nc` is
`(4, 2, 0) = κ_2(-w₀ ν)`, and `κ_1^∨ = (4, -1, 3) = κ_1(-w₀ ν)`. -/
theorem serreDualWeight_stratumBundleWeight_kostantRep_two :
    serreDualWeight _ (rationalRootBase.{u} 2) (leviSupport 2) (leviLongestElement 2)
        (integralWeight ![-3, -5, 2]) = integralWeight ![4, 2, 0] ∧
      stratumBundleWeight _ (rationalRootBase.{u} 2) (leviLongestElement 2) (kostantRep 2 2)
        (integralWeight ![0, -2, -4]) = integralWeight ![4, 2, 0] ∧
      serreDualWeight _ (rationalRootBase.{u} 2) (leviSupport 2) (leviLongestElement 2)
        (integralWeight ![0, -5, -1]) = integralWeight ![4, -1, 3] ∧
      stratumBundleWeight _ (rationalRootBase.{u} 2) (leviLongestElement 2) (kostantRep 2 1)
        (integralWeight ![0, -2, -4]) = integralWeight ![4, -1, 3] := by
  simp only [serreDualWeight_def, leviLongestElement_smul_integralWeight,
    twoParabolicWeylVector_leviSupport, stratumBundleWeight_kostantRep_integralWeight, ← map_neg,
    ← map_sub]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> congr 1 <;> funext a <;> fin_cases a <;> decide

/-! ### The compatible strata of `GL₂` -/

/-- **The compatible stratum of a weight `κ = (κ₀, κ₁)` of `GL₂` with `κ₁ - κ₀ ≥ 2`** is `w_0`, of
length `0`: `κ = κ_0(ν)` for the dominant weight `ν = (-κ₀ - 1, -κ₁ + 1)`. -/
theorem plusCompatibleStrata_one_of_two_le {x : Fin 2 → ℤ} (hx : 2 ≤ x 1 - x 0) :
    plusCompatibleStrata _ (rationalRootBase.{u} 1) (leviSupport 1) (leviLongestElement 1)
      (integralWeight x) = {kostantRep 1 0} := by
  have h : integralWeight.{u} x = stratumBundleWeight _ (rationalRootBase 1)
      (leviLongestElement 1) (kostantRep 1 0) (integralWeight ![-x 0 - 1, -x 1 + 1]) := by
    rw [stratumBundleWeight_kostantRep_integralWeight]
    congr 1
    funext a
    fin_cases a <;> simp [Fin.snoc]
  rw [h]
  refine plusCompatibleStrata_stratumBundleWeight_kostantRep 0
    (add_weylVector_mem_openDominantChamber _ _ ?_)
  rw [integralWeight_fin_two_mem_dominantChamber_iff]
  omega

/-- **The compatible stratum of a weight `κ = (κ₀, κ₁)` of `GL₂` with `κ₁ - κ₀ ≤ 0`** is `w_1`, of
length `1`: `κ = κ_1(ν)` for the dominant weight `ν = (-κ₁, -κ₀)`. -/
theorem plusCompatibleStrata_one_of_le_zero {x : Fin 2 → ℤ} (hx : x 1 - x 0 ≤ 0) :
    plusCompatibleStrata _ (rationalRootBase.{u} 1) (leviSupport 1) (leviLongestElement 1)
      (integralWeight x) = {kostantRep 1 1} := by
  have h : integralWeight.{u} x = stratumBundleWeight _ (rationalRootBase 1)
      (leviLongestElement 1) (kostantRep 1 1) (integralWeight ![-x 1, -x 0]) := by
    rw [stratumBundleWeight_kostantRep_integralWeight]
    congr 1
    funext a
    fin_cases a <;> simp [Fin.snoc]
  rw [h]
  refine plusCompatibleStrata_stratumBundleWeight_kostantRep 1
    (add_weylVector_mem_openDominantChamber _ _ ?_)
  rw [integralWeight_fin_two_mem_dominantChamber_iff]
  omega

/-- **Serre duality for `GL₂`**: the Serre dual of `κ = (κ₀, κ₁)` is `κ^∨ = (-κ₀ - 1, -κ₁ + 1)`,
which takes `k = κ₁ - κ₀` to `2 - k`. -/
theorem serreDualWeight_one (x : Fin 2 → ℤ) :
    serreDualWeight _ (rationalRootBase.{u} 1) (leviSupport 1) (leviLongestElement 1)
      (integralWeight x) = integralWeight ![-x 0 - 1, -x 1 + 1] := by
  rw [serreDualWeight_def, leviLongestElement_one, one_smul, twoParabolicWeylVector_leviSupport,
    ← map_neg, ← map_sub]
  congr 1
  funext a
  fin_cases a <;> simp

end TauCeti.SplitUnitary
