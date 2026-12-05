/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Basic

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Parahoric.Conj
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Valuation

/-!
# Base change of parahoric and Iwahori subgroups under equivalent valuations

When `ι : K →+* L` is a homomorphism of fields with valuation subrings `A : ValuationSubring K`
and `B : ValuationSubring L` satisfying `(B.valuation.comap ι).IsEquiv A.valuation`, entrywise
application `Matrix.GeneralLinearGroup.map ι : GL m K →* GL m L` preserves and reflects membership
in every parahoric subgroup `parahoricSubgroup τ (maximalIdeal B)`, the Iwahori subgroup
`iwahori m B`, and the pro-`p` Iwahori subgroup `iwahoriOne m B`, and maps pro-`p` Iwahori double
cosets over `K` into the corresponding double cosets over `L`.

## Main results

* `Valuation.IsEquiv.map_mem_map_parahoricSubgroup_iff`: pullback characterization of parahoric
  subgroups under equivalent valuations.
* `Valuation.IsEquiv.map_mem_map_iwahori_iff`: pullback characterization of Iwahori subgroups.
* `Valuation.IsEquiv.map_mem_map_iwahoriOne_iff`: pullback characterization of pro-`p` Iwahori
  subgroups for arbitrary valuation subrings.
* `Valuation.IsEquiv.map_mem_doubleCoset_map_iwahoriOne`: functoriality of pro-`p` Iwahori double
  cosets under `GeneralLinearGroup.map ι`.

## References

* Adapted from `grh-lean`
  (https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
  Apache 2.0, Copyright 2026 Anthropic PBC), `src/Lib/LocalGL/Iwahori/ParahoricStructure.lean`
  (`New.map_mem_proIwahori_iff_of_isEquiv`), generalized from `GL (Fin N)` over `ℤᵐ⁰`-valued fields
  to arbitrary finite index types, arbitrary valuation subrings, parahoric/Iwahori/pro-`p` Iwahori
  subgroups, and double cosets.
-/

public section

open Matrix TauCeti

namespace Valuation.IsEquiv

variable {K L : Type*} [Field K] [Field L] {A : ValuationSubring K} {B : ValuationSubring L}
  {ι : K →+* L}

/-- Under `ι : K →+* L` with `(B.valuation.comap ι).IsEquiv A.valuation`, `GeneralLinearGroup.map ι`
preserves and reflects membership in the image of `parahoricSubgroup τ (maximalIdeal A)`. -/
theorem map_mem_map_parahoricSubgroup_iff {m α : Type*} [Fintype m] [DecidableEq m]
    [LinearOrder α] (hι : (B.valuation.comap ι).IsEquiv A.valuation) (τ : m → α) {g : GL m K} :
    GeneralLinearGroup.map ι g ∈ (parahoricSubgroup τ (IsLocalRing.maximalIdeal B)).map
        (GeneralLinearGroup.map (algebraMap B L)) ↔
      g ∈ (parahoricSubgroup τ (IsLocalRing.maximalIdeal A)).map
        (GeneralLinearGroup.map (algebraMap A K)) := by
  rw [mem_map_parahoricSubgroup_iff, mem_map_parahoricSubgroup_iff]
  have hdet : (GeneralLinearGroup.map ι g : Matrix m m L).det = ι (g : Matrix m m K).det := by
    simp [RingHom.map_det]
  have hle (x : K) : B.valuation (ι x) ≤ 1 ↔ A.valuation x ≤ 1 := by
    simpa only [Valuation.comap_apply] using hι.le_one_iff_le_one (x := x)
  have hlt (x : K) : B.valuation (ι x) < 1 ↔ A.valuation x < 1 := by
    simpa only [Valuation.comap_apply] using hι.lt_one_iff_lt_one (x := x)
  have heq (x : K) : B.valuation (ι x) = 1 ↔ A.valuation x = 1 := by
    simpa only [Valuation.comap_apply] using hι.eq_one_iff_eq_one (x := x)
  simp only [GeneralLinearGroup.map_apply, hdet, hle, hlt, heq]

/-- Under `ι : K →+* L` with `(B.valuation.comap ι).IsEquiv A.valuation`, `GeneralLinearGroup.map ι`
preserves and reflects membership in the Iwahori subgroup. -/
theorem map_mem_map_iwahori_iff {m : Type*} [Fintype m] [LinearOrder m]
    (hι : (B.valuation.comap ι).IsEquiv A.valuation) {g : GL m K} :
    GeneralLinearGroup.map ι g ∈ (iwahori m B).map (GeneralLinearGroup.map (algebraMap B L)) ↔
      g ∈ (iwahori m A).map (GeneralLinearGroup.map (algebraMap A K)) := by
  rw [iwahori, iwahori, ← parahoricSubgroup_toDual_eq_upperTriangularCongruenceSubgroup,
    ← parahoricSubgroup_toDual_eq_upperTriangularCongruenceSubgroup]
  exact hι.map_mem_map_parahoricSubgroup_iff OrderDual.toDual

/-- Under `ι : K →+* L` with `(B.valuation.comap ι).IsEquiv A.valuation`, `GeneralLinearGroup.map ι`
preserves and reflects membership in the pro-`p` Iwahori subgroup. -/
theorem map_mem_map_iwahoriOne_iff {m : Type*} [Fintype m] [LinearOrder m]
    (hι : (B.valuation.comap ι).IsEquiv A.valuation) {g : GL m K} :
    GeneralLinearGroup.map ι g ∈ (iwahoriOne m B).map (GeneralLinearGroup.map (algebraMap B L)) ↔
      g ∈ (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)) := by
  have hle (x : K) : B.valuation (ι x) ≤ 1 ↔ A.valuation x ≤ 1 := by
    simpa only [Valuation.comap_apply] using hι.le_one_iff_le_one (x := x)
  have hlt (x : K) : B.valuation (ι x) < 1 ↔ A.valuation x < 1 := by
    simpa only [Valuation.comap_apply] using hι.lt_one_iff_lt_one (x := x)
  simp only [mem_map_iwahoriOne_iff, GeneralLinearGroup.map_apply, ← map_one ι, ← _root_.map_sub ι,
    hle, hlt]

/-- Under `ι : K →+* L` with `(B.valuation.comap ι).IsEquiv A.valuation`, `GeneralLinearGroup.map ι`
maps pro-`p` Iwahori double cosets `I₁ x I₁` over `K` into `I₁ (ι x) I₁` over `L`. -/
theorem map_mem_doubleCoset_map_iwahoriOne {m : Type*} [Fintype m] [LinearOrder m]
    (hι : (B.valuation.comap ι).IsEquiv A.valuation) {x g : GL m K}
    (hg : g ∈ DoubleCoset.doubleCoset x
      ((iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)))
      ((iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)))) :
    GeneralLinearGroup.map ι g ∈ DoubleCoset.doubleCoset (GeneralLinearGroup.map ι x)
      ((iwahoriOne m B).map (GeneralLinearGroup.map (algebraMap B L)))
      ((iwahoriOne m B).map (GeneralLinearGroup.map (algebraMap B L))) := by
  obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hg
  rw [map_mul, map_mul]
  exact DoubleCoset.mem_doubleCoset.mpr
    ⟨GeneralLinearGroup.map ι k₁, hι.map_mem_map_iwahoriOne_iff.mpr hk₁,
      GeneralLinearGroup.map ι k₂, hι.map_mem_map_iwahoriOne_iff.mpr hk₂, rfl⟩

end Valuation.IsEquiv
