/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Dominance
public import TauCeti.NumberTheory.HigherColeman.Weight
import TauCeti.LinearAlgebra.RootSystem.Weyl.DominantIntegral

/-!
# The normalizing characters of the stratum Hecke operators

Let `ρ` be the Weyl vector, `w₀` the longest element of the Weyl group of the Levi subgroup `M` of
a parabolic, and `ν_w(κ) = -w⁻¹ w₀ (κ + ρ) - ρ` the torus weight of a bundle weight `κ` on the
stratum `w` (`TauCeti.stratumTorusWeight`). Call `w` *compatible* with `κ` when `-w⁻¹ w₀ (κ + ρ)`
is dominant; the compatible Kostant representatives form `C_κ⁺` (`TauCeti.plusCompatibleStrata`).
Boxer and Pilloni normalize the Hecke operator of a strictly dominant torus element `t` on the
stratum `w` by the scalar `ν_w(κ)(t)`, and the global operator by the scalar of a compatible
stratum. On another stratum `w'` the two normalizations differ by the character
`ν_w(κ) - ν_{w'}(κ)`. This file proves the algebra behind these normalizations, for any `w₀`.

* The global scalar does not depend on the compatible stratum: a Weyl orbit contains only one
  dominant weight, so if `w` is compatible, then `ν_{w'}(κ) = ν_w(κ)` exactly when `w'` is.
* For `w` compatible, `ν_w(κ)` is the largest torus weight. For every `w'`, the character
  `ν_w(κ) - ν_{w'}(κ)` is `x - w'⁻¹ w x` for the dominant weight `x = -w⁻¹ w₀ (κ + ρ)`, and a
  dominant weight strictly maximizes over its Weyl orbit the pairing with every coweight positive
  on the simple roots. So if `w'` is not compatible, the character pairs strictly positively with
  every such coweight: the exponent of `p` in the factor relating the two normalizations on the
  stratum `w'` is positive. For integral `κ` the character is moreover a natural sum of simple
  roots, `x` being dominant integral.

The trace factor `w⁻¹ w₀ ρ + ρ` of the stratum `w` is computed in
`TauCeti.inv_mul_smul_weylVector_add_weylVector`.

## Main results

* `TauCeti.stratumTorusWeight_eq_stratumTorusWeight_iff`: the torus weight is the same on all the
  strata compatible with `κ`, and only on those.
* `TauCeti.rootLE_stratumTorusWeight`: for integral `κ`, the torus weight of a compatible stratum
  lies above every other one in integral root dominance.
* `TauCeti.toLinearMap_stratumTorusWeight_sub_apply_pos`: the difference with the torus weight of
  an incompatible stratum pairs strictly positively with every coweight positive on the simple
  roots, for every `κ`.

## References

* G. Boxer and V. Pilloni, *Higher Hida theory for Siegel modular forms*, §4.3.
-/

public section

namespace TauCeti

open RootPairing

universe u v w x

variable {ι : Type u} {R : Type v} {M : Type w} {N : Type x}
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} [Finite ι] {b : P.Base} [Invertible (2 : R)] [LinearOrder R]
  [IsStrictOrderedRing R] [P.IsCrystallographic] [P.IsReduced] {w₀ w : P.weylGroup} {κ : M}

omit [P.IsCrystallographic] [P.IsReduced] in
/-- The torus weights of two strata differ by `x - w'⁻¹ w x`, for `x = -w⁻¹ w₀ (κ + ρ)`. -/
private theorem stratumTorusWeight_sub_stratumTorusWeight (w' : P.weylGroup) :
    stratumTorusWeight P b w₀ w κ - stratumTorusWeight P b w₀ w' κ =
      -((w⁻¹ * w₀) • (κ + weylVector P b)) -
        (w'⁻¹ * w) • -((w⁻¹ * w₀) • (κ + weylVector P b)) := by
  rw [← add_sub_add_right_eq_sub _ _ (weylVector P b), stratumTorusWeight_add_weylVector,
    stratumTorusWeight_add_weylVector, smul_neg, smul_smul, mul_assoc, mul_inv_cancel_left]

/-- **All the strata compatible with `κ` have the same torus weight.** If `-w⁻¹ w₀ (κ + ρ)` is
dominant, then `ν_{w'}(κ) = ν_w(κ)` exactly when `-w'⁻¹ w₀ (κ + ρ)` is dominant too, since a Weyl
orbit contains only one dominant weight. In particular `ν_w(κ)` is the same for every `w ∈ C_κ⁺`. -/
theorem stratumTorusWeight_eq_stratumTorusWeight_iff {w' : P.weylGroup}
    (hw : -((w⁻¹ * w₀) • (κ + weylVector P b)) ∈ dominantChamber P b) :
    stratumTorusWeight P b w₀ w' κ = stratumTorusWeight P b w₀ w κ ↔
      -((w'⁻¹ * w₀) • (κ + weylVector P b)) ∈ dominantChamber P b := by
  have := P.flip_isReduced
  rw [← add_left_inj (weylVector P b), stratumTorusWeight_add_weylVector,
    stratumTorusWeight_add_weylVector]
  refine ⟨fun h ↦ h ▸ hw, fun hw' ↦ eq_of_mem_orbit_of_mem_dominantChamber P b ?_ hw hw'⟩
  rw [← smul_neg, ← smul_neg]
  exact MulAction.smul_mem_orbit_smul _ _ _

/-- **The torus weight of a compatible stratum is the largest.** If `κ` is integral and
`x = -w⁻¹ w₀ (κ + ρ)` is dominant, then `ν_w(κ) - ν_{w'}(κ) = x - w'⁻¹ w x` is a natural sum of
simple roots for every `w'`, because `x` is dominant integral. -/
theorem rootLE_stratumTorusWeight (hκ : ∀ i ∈ b.support, ∃ n : ℤ, P.coroot' i κ = n)
    (hw : -((w⁻¹ * w₀) • (κ + weylVector P b)) ∈ dominantChamber P b) (w' : P.weylGroup) :
    P.rootLE b (stratumTorusWeight P b w₀ w' κ) (stratumTorusWeight P b w₀ w κ) := by
  -- `κ + ρ` takes integral values on all the coroots, hence so does its Weyl translate `x`
  have hint (j : ι) : ∃ n : ℤ, P.coroot' j (-((w⁻¹ * w₀) • (κ + weylVector P b))) = n := by
    obtain ⟨n, hn⟩ := P.exists_intCast_eq_coroot'_of_forall_mem_support b (fun i hi ↦ by
      obtain ⟨n, hn⟩ := hκ i hi
      exact ⟨n + 1, by rw [coroot'_add_weylVector P b hi, hn, Int.cast_add, Int.cast_one]⟩)
      (P.weylGroupToPerm (w⁻¹ * w₀)⁻¹ j)
    refine ⟨-n, ?_⟩
    rw [map_neg, ← P.coroot'_weylGroupToPerm_smul (w⁻¹ * w₀)⁻¹ j, inv_smul_smul, hn,
      Int.cast_neg]
  have hnat (i : ι) (hi : i ∈ b.support) :
      ∃ n : ℕ, P.coroot' i (-((w⁻¹ * w₀) • (κ + weylVector P b))) = n := by
    obtain ⟨n, hn⟩ := hint i
    have h0 : (0 : R) ≤ n := hn ▸ (mem_dominantChamber P b _).mp hw i hi
    lift n to ℕ using Int.cast_nonneg_iff.mp h0
    exact ⟨n, by rw [hn, Int.cast_natCast]⟩
  rw [rootLE_iff_sub_mem_posRootCone, stratumTorusWeight_sub_stratumTorusWeight]
  exact sub_weylGroup_smul_mem_posRootCone_of_dominantIntegral hnat _

/-- **The normalizing character of an incompatible stratum is positive.** If `-w⁻¹ w₀ (κ + ρ)` is
dominant and `-w'⁻¹ w₀ (κ + ρ)` is not, then `ν_w(κ) - ν_{w'}(κ)` pairs strictly positively with
every coweight `c` that is positive on the simple roots: it is `x - w'⁻¹ w x` for the dominant
weight `x = -w⁻¹ w₀ (κ + ρ)`, which strictly maximizes the pairing with `c` over its Weyl orbit
(`TauCeti.toLinearMap_smul_apply_lt_of_mem_dominantChamber`). For the cocharacter `λ'` of a
strictly dominant torus element `t = λ'(p) u` this pairing is the exponent of `p` in the scalar
`(ν_w(κ) - ν_{w'}(κ))(t)` relating the normalizations on the stratum `w'`. -/
theorem toLinearMap_stratumTorusWeight_sub_apply_pos {w' : P.weylGroup}
    (hw : -((w⁻¹ * w₀) • (κ + weylVector P b)) ∈ dominantChamber P b)
    (hw' : -((w'⁻¹ * w₀) • (κ + weylVector P b)) ∉ dominantChamber P b) {c : N}
    (hc : ∀ i ∈ b.support, 0 < P.root' i c) :
    0 < P.toLinearMap (stratumTorusWeight P b w₀ w κ - stratumTorusWeight P b w₀ w' κ) c := by
  rw [stratumTorusWeight_sub_stratumTorusWeight, map_sub, LinearMap.sub_apply, sub_pos]
  refine toLinearMap_smul_apply_lt_of_mem_dominantChamber P b hw (fun h ↦ hw' ?_) hc
  rw [smul_neg, smul_smul, mul_assoc, mul_inv_cancel_left] at h
  exact h ▸ hw

end TauCeti
