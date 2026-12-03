/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Dominant
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Basic

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Valuation

/-!
# Base change of parahoric, Iwahori, and dominant torus subgroups under equivalent valuations

Let `ι : R →+* S` be a ring homomorphism between valued rings with `(w.comap ι).IsEquiv v`.
Entrywise application of `ι` preserves and reflects membership in `TauCeti.dominantTorus` and
`Valuation.dominantDiagSubmonoid`, as well as strict monotonicity of diagonal entry valuations.

When `ι : K →+* L` is a homomorphism of fields with valuation subrings `A : ValuationSubring K`
and `B : ValuationSubring L` satisfying `(B.valuation.comap ι).IsEquiv A.valuation`, entrywise
application `Matrix.GeneralLinearGroup.map ι : GL m K →* GL m L` preserves and reflects membership
in `GL_m(B)`, every parahoric subgroup `parahoricSubgroup τ (maximalIdeal B)`, the Iwahori
subgroup `iwahori m B`, and the pro-`p` Iwahori subgroup `iwahoriOne m B`, and maps pro-`p` Iwahori
double cosets over `K` into the corresponding double cosets over `L`.

## Main results

* `TauCeti.map_mem_dominantTorus_iff_of_isEquiv`,
  `TauCeti.strictMono_valuation_comp_map_iff_of_isEquiv`,
  `TauCeti.map_diagGL_mem_dominantDiagSubmonoid_iff_of_isEquiv`: invariance of dominant tori and
  strict monotonicity under equivalent valuations.
* `TauCeti.map_mem_map_parahoricSubgroup_iff_of_isEquiv`,
  `TauCeti.map_mem_range_map_algebraMap_iff_of_isEquiv`,
  `TauCeti.map_mem_map_iwahori_iff_of_isEquiv`, `TauCeti.map_mem_map_iwahoriOne_iff_of_isEquiv`:
  pullback characterizations of parahoric, integral, Iwahori, and pro-`p` Iwahori subgroups.
* `TauCeti.map_mem_doubleCoset_map_iwahoriOne_of_isEquiv`: functoriality of pro-`p` Iwahori
  double cosets under `GeneralLinearGroup.map ι`.

## References

* Adapted from `grh-lean`
  (https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
  Apache 2.0, Copyright 2026 Anthropic PBC), `src/Lib/LocalGL/Iwahori/ParahoricStructure.lean`
  (`New.map_mem_proIwahori_iff_of_isEquiv`), generalized from `GL (Fin N)` over `ℤᵐ⁰`-valued fields
  to arbitrary finite index types, arbitrary valuation subrings, parahoric/Iwahori/pro-`p` Iwahori
  subgroups, dominant tori, and double cosets.
-/

public section

namespace TauCeti

open Matrix

section DominantTorus

variable {R S Γ₀ Γ₀' m : Type*} [Ring R] [Ring S]
  [LinearOrderedCommMonoidWithZero Γ₀] [LinearOrderedCommMonoidWithZero Γ₀'] [Preorder m]
  {v : Valuation R Γ₀} {w : Valuation S Γ₀'} {ι : R →+* S}

/-- Under `ι : R →+* S` with `(w.comap ι).IsEquiv v`, `t : m → Rˣ` maps into `dominantTorus m w`
iff `t ∈ dominantTorus m v`. -/
theorem map_mem_dominantTorus_iff_of_isEquiv (hι : (w.comap ι).IsEquiv v) {t : m → Rˣ} :
    (fun i ↦ Units.map ι.toMonoidHom (t i)) ∈ dominantTorus m w ↔ t ∈ dominantTorus m v := by
  simp only [mem_dominantTorus_iff, Monotone]
  refine forall₂_congr fun i j ↦ imp_congr_right fun _ ↦ ?_
  simpa only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    Valuation.comap_apply] using hι (t i : R) (t j : R)

/-- Under `ι : R →+* S` with `(w.comap ι).IsEquiv v`, `i ↦ w (ι (t i))` is strictly increasing
iff `i ↦ v (t i)` is strictly increasing. -/
theorem strictMono_valuation_comp_map_iff_of_isEquiv (hι : (w.comap ι).IsEquiv v) {t : m → Rˣ} :
    (StrictMono fun i ↦ w (ι (t i : R))) ↔ StrictMono fun i ↦ v (t i : R) := by
  refine forall₂_congr fun i j ↦ imp_congr_right fun _ ↦ ?_
  simpa only [Valuation.comap_apply] using hι.lt_iff_lt (x := (t i : R)) (y := (t j : R))

end DominantTorus

section DominantDiag

variable {R S Γ₀ Γ₀' m : Type*} [CommRing R] [CommRing S]
  [LinearOrderedCommMonoidWithZero Γ₀] [LinearOrderedCommMonoidWithZero Γ₀']
  [Fintype m] [DecidableEq m] [Preorder m]
  {v : Valuation R Γ₀} {w : Valuation S Γ₀'} {ι : R →+* S}

/-- Under `ι : R →+* S` with `(w.comap ι).IsEquiv v`, `GeneralLinearGroup.map ι (diagGL t)` lies
in `w.dominantDiagSubmonoid m` iff `diagGL t ∈ v.dominantDiagSubmonoid m`. -/
theorem map_diagGL_mem_dominantDiagSubmonoid_iff_of_isEquiv
    (hι : (w.comap ι).IsEquiv v) {t : m → Rˣ} :
    GeneralLinearGroup.map ι (diagGL t) ∈ w.dominantDiagSubmonoid m ↔
      diagGL t ∈ v.dominantDiagSubmonoid m := by
  have hdiag : GeneralLinearGroup.map ι (diagGL t) =
      diagGL fun i ↦ Units.map ι.toMonoidHom (t i) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiag, Valuation.diagGL_mem_dominantDiagSubmonoid_iff,
    Valuation.diagGL_mem_dominantDiagSubmonoid_iff]
  simpa only [mem_dominantTorus_iff] using map_mem_dominantTorus_iff_of_isEquiv (m := m) hι (t := t)

end DominantDiag

section ValuationSubring

variable {K L : Type*} [Field K] [Field L] {A : ValuationSubring K} {B : ValuationSubring L}
  {ι : K →+* L}

/-- Under `ι : K →+* L` with `(B.valuation.comap ι).IsEquiv A.valuation`, `GeneralLinearGroup.map ι`
preserves and reflects membership in the image of `parahoricSubgroup τ (maximalIdeal A)`. -/
theorem map_mem_map_parahoricSubgroup_iff_of_isEquiv {m α : Type*} [Fintype m] [DecidableEq m]
    [LinearOrder α] (τ : m → α) (hι : (B.valuation.comap ι).IsEquiv A.valuation) {g : GL m K} :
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

/-- Under `ι : K →+* L` with `(B.valuation.comap ι).IsEquiv A.valuation`, `g.map ι` lies in the
image of `GL_m(B)` in `GL_m(L)` iff `g` lies in the image of `GL_m(A)` in `GL_m(K)`. -/
theorem map_mem_range_map_algebraMap_iff_of_isEquiv {m : Type*} [Fintype m] [DecidableEq m]
    (hι : (B.valuation.comap ι).IsEquiv A.valuation) {g : GL m K} :
    GeneralLinearGroup.map ι g ∈ (GeneralLinearGroup.map (algebraMap B L)).range ↔
      g ∈ (GeneralLinearGroup.map (algebraMap A K)).range := by
  have hA : parahoricSubgroup (fun _ : m ↦ ()) (IsLocalRing.maximalIdeal A) = ⊤ := by ext; simp
  have hB : parahoricSubgroup (fun _ : m ↦ ()) (IsLocalRing.maximalIdeal B) = ⊤ := by ext; simp
  rw [MonoidHom.range_eq_map, MonoidHom.range_eq_map, ← hA, ← hB]
  exact map_mem_map_parahoricSubgroup_iff_of_isEquiv (fun _ : m ↦ ()) hι

/-- Under `ι : K →+* L` with `(B.valuation.comap ι).IsEquiv A.valuation`, `GeneralLinearGroup.map ι`
preserves and reflects membership in the Iwahori subgroup. -/
theorem map_mem_map_iwahori_iff_of_isEquiv {m : Type*} [Fintype m] [LinearOrder m]
    (hι : (B.valuation.comap ι).IsEquiv A.valuation) {g : GL m K} :
    GeneralLinearGroup.map ι g ∈ (iwahori m B).map (GeneralLinearGroup.map (algebraMap B L)) ↔
      g ∈ (iwahori m A).map (GeneralLinearGroup.map (algebraMap A K)) := by
  rw [iwahori, iwahori, ← parahoricSubgroup_toDual_eq_upperTriangularCongruenceSubgroup,
    ← parahoricSubgroup_toDual_eq_upperTriangularCongruenceSubgroup]
  exact map_mem_map_parahoricSubgroup_iff_of_isEquiv OrderDual.toDual hι

/-- Under `ι : K →+* L` with `(B.valuation.comap ι).IsEquiv A.valuation`, `GeneralLinearGroup.map ι`
preserves and reflects membership in the pro-`p` Iwahori subgroup. -/
theorem map_mem_map_iwahoriOne_iff_of_isEquiv {m : Type*} [Fintype m] [LinearOrder m]
    (hι : (B.valuation.comap ι).IsEquiv A.valuation) {g : GL m K} :
    GeneralLinearGroup.map ι g ∈ (iwahoriOne m B).map (GeneralLinearGroup.map (algebraMap B L)) ↔
      g ∈ (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)) := by
  rw [mem_map_iwahoriOne_iff, mem_map_iwahoriOne_iff]
  have hle (x : K) : B.valuation (ι x) ≤ 1 ↔ A.valuation x ≤ 1 := by
    simpa only [Valuation.comap_apply] using hι.le_one_iff_le_one (x := x)
  have hlt (x : K) : B.valuation (ι x) < 1 ↔ A.valuation x < 1 := by
    simpa only [Valuation.comap_apply] using hι.lt_one_iff_lt_one (x := x)
  simp only [GeneralLinearGroup.map_apply, ← map_one ι, ← map_sub ι, hle, hlt]

/-- Under `ι : K →+* L` with `(B.valuation.comap ι).IsEquiv A.valuation`, `GeneralLinearGroup.map ι`
maps pro-`p` Iwahori double cosets `I₁ x I₁` over `K` into `I₁ (ι x) I₁` over `L`. -/
theorem map_mem_doubleCoset_map_iwahoriOne_of_isEquiv {m : Type*} [Fintype m] [LinearOrder m]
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
    ⟨GeneralLinearGroup.map ι k₁, (map_mem_map_iwahoriOne_iff_of_isEquiv hι).mpr hk₁,
     GeneralLinearGroup.map ι k₂, (map_mem_map_iwahoriOne_iff_of_isEquiv hι).mpr hk₂, rfl⟩

end ValuationSubring

end TauCeti
