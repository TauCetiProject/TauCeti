/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.DotAction
public import TauCeti.NumberTheory.HigherColeman.Weight
import TauCeti.GroupTheory.Coxeter.LongestElement
import TauCeti.LinearAlgebra.RootSystem.Reduced
import TauCeti.LinearAlgebra.RootSystem.Weyl.Group

/-!
# The bundle weights of the strata

Let `J` be a set of simple roots, with Levi subgroup `M`, Levi Weyl group `W_M` and longest
element `w₀,M` of `W_M`, and let `w ∈ ^MW` be a Kostant representative, the minimal element of its
coset `W_M w`. To a weight `ν` of the torus, higher Coleman theory attaches on the stratum `w` the
bundle weight `κ_w(ν) = -w₀,M w (ν + ρ) - ρ` (`TauCeti.stratumBundleWeight`). This file proves the
three properties of these weights that the cohomological weight dictionary relies on.

* **`κ_w(ν)` is dominant for `M`** when `ν` is dominant: `w₀,M` sends a simple root `αⱼ` of `M`
  to the negative of a positive root of `M`, which `w⁻¹` keeps positive, so `⟨κ_w(ν) + ρ, αⱼ^∨⟩`
  is the pairing of `ν + ρ` with a positive coroot, at least `1`.
* **`w` is the only stratum compatible with `κ_w(ν)`** for the `+` supports, `C_{κ_w(ν)}⁺ = {w}`,
  when `ν + ρ` is strictly dominant. So the bundle of weight `κ_w(ν)` contributes in the degree
  `ℓ(w)` of the stratum.
* **Serre duality** is `κ_w(ν)^∨ = w (ν + ρ) - ρ = κ_{w₀,M w w₀}(-w₀ ν)`, the dot action of `w`
  on `ν`, where `w₀` is the longest element of `W`.

## Main results

* `TauCeti.coroot'_stratumBundleWeight_nonneg`: `κ_w(ν)` is dominant for the Levi subgroup.
* `TauCeti.plusCompatibleStrata_stratumBundleWeight`: `C_{κ_w(ν)}⁺ = {w}`.
* `TauCeti.plusCompatibleStrata_eq_singleton`: the same, read off the torus weight `ν_w(κ)`.
* `TauCeti.serreDualWeight_stratumBundleWeight`: `κ_w(ν)^∨ = w (ν + ρ) - ρ`.
* `TauCeti.stratumBundleWeight_mul_mul_longestElement`: `κ_{w₀,M w w₀}(-w₀ ν) = w (ν + ρ) - ρ`.

## References

* G. Boxer and V. Pilloni, *Higher Coleman theory*, §1.1 and §5.11.
-/

public section

namespace TauCeti

open RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N} [Finite ι] [CharZero R] [Invertible (2 : R)]
  {b : P.Base} {J : Set b.support} {w₀ : P.weylGroup}

/-! ### Serre duality -/

section SerreDual

variable [IsDomain R] [P.IsCrystallographic] [P.IsReduced]

/-- **Twisting a stratum by the longest elements** gives the dot action:
`κ_{w₀,M w w₀}(-w₀ ν) = w (ν + ρ) - ρ`, for an involution `w₀,M` and the longest element `w₀` of
the Weyl group. -/
theorem stratumBundleWeight_mul_mul_longestElement (h₀ : w₀ * w₀ = 1) (w : P.weylGroup)
    (ν : M) :
    stratumBundleWeight P b w₀ (w₀ * w * longestElement P b) (-(longestElement P b • ν)) =
      dotAction P b w ν := by
  have h : (w₀ * (w₀ * w * longestElement P b)) •
      (-(longestElement P b • ν) + weylVector P b) = -(w • (ν + weylVector P b)) := by
    rw [← mul_assoc, ← mul_assoc, h₀, one_mul, mul_smul, smul_add (longestElement P b),
      smul_neg (longestElement P b), smul_smul_longestElement, longestElement_smul_weylVector,
      ← neg_add, smul_neg]
  rw [stratumBundleWeight_def, dotAction_def, h, neg_neg]

variable (hw₀ : w₀ ∈ (weylCoxeterSystem P b).parabolic J)
  (hmax : ∀ v ∈ (weylCoxeterSystem P b).parabolic J,
    (weylCoxeterSystem P b).length v ≤ (weylCoxeterSystem P b).length w₀)

include hw₀ hmax in
/-- **The Serre dual of a bundle weight is the dot action**: `κ_w(ν)^∨ = w (ν + ρ) - ρ`, for
`w₀,M` the longest element of the Levi Weyl group. -/
theorem serreDualWeight_stratumBundleWeight (w : P.weylGroup) (ν : M) :
    serreDualWeight P b J w₀ (stratumBundleWeight P b w₀ w ν) = dotAction P b w ν := by
  have h := serreDualWeight_add_weylVector hw₀ hmax (stratumBundleWeight P b w₀ w ν)
  rw [stratumBundleWeight_add_weylVector, smul_neg, neg_neg, smul_smul, ← mul_assoc,
    (weylCoxeterSystem P b).mul_self_of_forall_length_le hw₀ hmax, one_mul,
    ← dotAction_add_weylVector] at h
  exact add_right_cancel h

end SerreDual

/-! ### Dominance for the Levi subgroup -/

section Levi

variable [LinearOrder R] [IsStrictOrderedRing R] [P.IsCrystallographic] [P.IsReduced]
  (hw₀ : w₀ ∈ (weylCoxeterSystem P b).parabolic J)
  (hmax : ∀ v ∈ (weylCoxeterSystem P b).parabolic J,
    (weylCoxeterSystem P b).length v ≤ (weylCoxeterSystem P b).length w₀)
  {w : P.weylGroup} (hw : (weylCoxeterSystem P b).IsMinimalCosetRep J w⁻¹) {ν : M}
  (hν : ν ∈ dominantChamber P b)

include hw₀ hmax hw hν in
/-- **`κ_w(ν) + ρ` is strictly dominant for the Levi subgroup, with integral margin**: for a
Kostant representative `w` and a dominant `ν`, `⟨κ_w(ν) + ρ, αⱼ^∨⟩ ≥ 1` for every simple root `αⱼ`
of `J`. It is the pairing of `ν + ρ` with the coroot of the positive root `-w⁻¹ w₀,M αⱼ`. -/
theorem one_le_coroot'_stratumBundleWeight_add_weylVector {j : b.support} (hj : j ∈ J) :
    1 ≤ P.coroot' j (stratumBundleWeight P b w₀ w ν + weylVector P b) := by
  let := P.indexNeg
  have := P.flip_isReduced
  have hj₀ : P.weylGroupToPerm w₀ (P.weylGroupToPerm w₀ j) = j := by
    rw [← Equiv.Perm.mul_apply, ← map_mul,
      (weylCoxeterSystem P b).mul_self_of_forall_length_le hw₀ hmax, map_one,
      Equiv.Perm.one_apply]
  have hjpos : b.IsPos (j : ι) := b.isPos_of_mem_support j.property
  -- `w₀,M` makes the simple root `αⱼ` of `M` negative, ...
  have hneg : b.IsPos (-P.weylGroupToPerm w₀ j) := by
    have hinv : (j : ι) ∈ inversions P b w₀ := by
      rw [inversions_eq_posRoots_inter_leviRoots hw₀ hmax]
      exact ⟨(mem_posRoots P b _).mpr hjpos, coe_mem_leviRoots hj⟩
    exact (Base.IsPos.neg_iff_not b _).mpr ((mem_inversions P b w₀ _).mp hinv).2
  -- ... and `-w₀,M αⱼ` is a root of `M`: otherwise `w₀,M ∈ W_M` would carry it to the root `-αⱼ`
  -- of the unipotent radical, which is negative.
  have hlevi : -P.weylGroupToPerm w₀ j ∈ leviRoots P b J := by
    by_contra h
    have hu := (weylGroupToPerm_mem_unipotentRoots_iff P b J hw₀).mpr
      (mem_unipotentRoots.mpr ⟨hneg, h⟩)
    rw [weylGroupToPerm_neg, hj₀] at hu
    exact (Base.IsPos.neg_iff_not b _).mp (mem_unipotentRoots.mp hu).1 hjpos
  -- The Kostant representative `w⁻¹` keeps the positive root `-w₀,M αⱼ` of `M` positive.
  have hpos := (mem_posRoots P b _).mpr (isMinimalCosetRep_iff_forall_isPos.mp hw _ hneg hlevi)
  have key : P.coroot' j (stratumBundleWeight P b w₀ w ν + weylVector P b) =
      P.coroot' (P.weylGroupToPerm w⁻¹ (-P.weylGroupToPerm w₀ j)) (ν + weylVector P b) := by
    rw [stratumBundleWeight_add_weylVector, map_neg, weylGroupToPerm_neg, indexNeg_neg,
      coroot'_reflectionPerm_self, LinearMap.neg_apply, neg_inj,
      ← coroot'_weylGroupToPerm_smul P (w₀ * w)⁻¹ (j : ι), inv_smul_smul, mul_inv_rev,
      (weylCoxeterSystem P b).inv_eq_of_forall_length_le hw₀ hmax, map_mul,
      Equiv.Perm.mul_apply]
  rw [key, map_add]
  have h₁ := coroot'_nonneg_of_mem_posRoots P b hν hpos
  have h₂ := one_le_coroot'_weylVector_of_mem_posRoots P b hpos
  linarith

include hw₀ hmax hw hν in
/-- **`κ_w(ν)` is dominant for the Levi subgroup**: for a Kostant representative `w` and a
dominant `ν`, `⟨κ_w(ν), αⱼ^∨⟩ ≥ 0` for every simple root `αⱼ` of `J`. -/
theorem coroot'_stratumBundleWeight_nonneg {j : b.support} (hj : j ∈ J) :
    0 ≤ P.coroot' j (stratumBundleWeight P b w₀ w ν) := by
  have h := one_le_coroot'_stratumBundleWeight_add_weylVector hw₀ hmax hw hν hj
  rw [map_add, coroot'_weylVector P b j.property] at h
  linarith

end Levi

/-! ### The compatible stratum -/

section Compatible

variable [LinearOrder R] [IsStrictOrderedRing R] [P.IsCrystallographic] [P.IsReduced]
  {w : P.weylGroup}

/-- **The stratum `w` is the only one compatible with `κ_w(ν)`**: for an involution `w₀,M`, a
Kostant representative `w` and a strictly dominant `ν + ρ`, `C_{κ_w(ν)}⁺ = {w}`. -/
theorem plusCompatibleStrata_stratumBundleWeight (h₀ : w₀ * w₀ = 1)
    (hw : (weylCoxeterSystem P b).IsMinimalCosetRep J w⁻¹) {ν : M}
    (hν : ν + weylVector P b ∈ openDominantChamber P b) :
    plusCompatibleStrata P b J w₀ (stratumBundleWeight P b w₀ w ν) = {w} := by
  have := P.flip_isReduced
  have hκ : -((w⁻¹ * w₀) • (stratumBundleWeight P b w₀ w ν + weylVector P b)) =
      ν + weylVector P b := by
    rw [stratumBundleWeight_add_weylVector, smul_neg, neg_neg, smul_smul, mul_assoc,
      ← mul_assoc w₀, h₀, one_mul, inv_mul_cancel, one_smul]
  have hmem : w ∈ plusCompatibleStrata P b J w₀ (stratumBundleWeight P b w₀ w ν) :=
    mem_plusCompatibleStrata.mpr ⟨hw, hκ ▸ openDominantChamber_subset_dominantChamber P b hν⟩
  have hreg : IsRegularWeight P (stratumBundleWeight P b w₀ w ν + weylVector P b) := by
    rw [stratumBundleWeight_add_weylVector, isRegularWeight_neg, isRegularWeight_smul]
    exact isRegularWeight_of_mem_openDominantChamber P b hν
  exact Set.eq_singleton_iff_unique_mem.mpr
    ⟨hmem, fun _ hw' ↦ plusCompatibleStrata_subsingleton hreg hw' hmem⟩

/-- **The compatible stratum, read off the torus weight**: for an involution `w₀,M` and a Kostant
representative `w` with `ν_w(κ) + ρ` strictly dominant, `C_κ⁺ = {w}`. -/
theorem plusCompatibleStrata_eq_singleton (h₀ : w₀ * w₀ = 1)
    (hw : (weylCoxeterSystem P b).IsMinimalCosetRep J w⁻¹) {κ : M}
    (hκ : stratumTorusWeight P b w₀ w κ + weylVector P b ∈ openDominantChamber P b) :
    plusCompatibleStrata P b J w₀ κ = {w} := by
  have h := plusCompatibleStrata_stratumBundleWeight h₀ hw hκ
  rwa [stratumBundleWeight_stratumTorusWeight h₀] at h

end Compatible

end TauCeti
