/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.RingTheory.Valuation.RamificationGroup
public import TauCeti.Algebra.Algebra.Equiv
public import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup
public import TauCeti.RingTheory.Valuation.Center
public import Mathlib.RingTheory.Unramified.Locus
import TauCeti.RingTheory.Valuation.Ramification.Group
import TauCeti.RingTheory.Valuation.ValuationSubring
import TauCeti.NumberTheory.NumberField.CMField.Basic

/-!
# The Galois group of a CM field inside that of its maximal real subfield

Let `K` be a CM field, `K⁺` its maximal real subfield and `Ω` a field extension of `K`. Restriction
of scalars embeds `Gal(Ω/K)` in `Gal(Ω/K⁺)`; its image is the subgroup fixing `K`
(`TauCeti.range_restrictScalarsHom_eq_embeddingSubgroup`), and it has index `2` when `Ω/K⁺` is
normal (`NumberField.IsCMField.index_range_restrictScalarsHom_eq_two`). An automorphism of `Ω/K⁺`
outside it acts on `K` as complex conjugation
(`NumberField.IsCMField.apply_algebraMap_of_notMem_range_restrictScalarsHom`). As `K` is totally
complex, no complex conjugation of `Ω` lies in it
(`NumberField.IsCMField.notMem_range_restrictScalarsHom_of_isConj`), so a complex conjugation `c`
of `Ω` is an element along which `AlgEquiv.restrictScalarsRetraction` retracts `Gal(Ω/K⁺)` onto
`Gal(Ω/K)`; it satisfies `c * c = 1` (`ComplexEmbedding.isConj_apply_apply`).

More generally, for a Galois extension `K/F` of number fields and a place `A` of `Ω` centred at a
prime of `𝓞 K` at which `K/F` is unramified, the inertia group of `A` over `F` lies in the image of
`Gal(Ω/K)` (`ValuationSubring.IsCenteredAt.map_inertiaSubgroup_le_range_restrictScalarsHom`).

## Provenance

Adapted from the folder `grh` of leanprover-community/riemann-hypothesis at bc0e48a9c6 (Apache
2.0, descended from https://github.com/lsernau/grh-lean), file
`src/New/Congruences/FirstOrder/KummerMaps.lean` (`New.Selmer.index_range_toGalPlus`,
`New.Selmer.notMem_range_toGalPlus`, `New.Selmer.inertiaGroup_le_range_toGalPlus`). There `Ω` is
the algebraic closure of `ℚ` and `K` contains a primitive `5040`-th root of unity; here `Ω` is any
extension of `K`, the complex conjugations are Mathlib's `NumberField.ComplexEmbedding.IsConj`,
and the inertia statement is made for any Galois extension of number fields, at each place at
which it is unramified (`Algebra.IsUnramifiedAt`).
-/

public noncomputable section



namespace ValuationSubring.IsCenteredAt

open NumberField

variable {F K Ω : Type*} [Field F] [Field K] [NumberField K] [Field Ω] [Algebra F K] [IsGalois F K]
  [Algebra K Ω] [Algebra F Ω] [IsScalarTower F K Ω]

/-- **`Gal(Ω/K)` contains the inertia where `K/F` is unramified.** For a Galois extension `K/F` of
number fields and a place `A` of `Ω` centred at a prime `w` of `𝓞 K` at which `K/F` is unramified,
the inertia group of `A` over `F` lies in the image of `Gal(Ω/K)`: an element of it restricts to an
element of the inertia group of `w` in `Gal(K/F)`, which is trivial. -/
theorem map_inertiaSubgroup_le_range_restrictScalarsHom {A : ValuationSubring Ω}
    {w : Ideal (𝓞 K)} [w.IsPrime] (hA : A.IsCenteredAt w) (hw : Algebra.IsUnramifiedAt (𝓞 F) w) :
    (A.inertiaSubgroup F).map (A.decompositionSubgroup F).subtype ≤
      (AlgEquiv.restrictScalarsHom F : Gal(Ω/K) →* Gal(Ω/F)).range := by
  rintro _ ⟨g, hg, rfl⟩
  rw [AlgEquiv.mem_range_restrictScalarsHom_iff_restrictNormal_eq_one]
  -- the restriction of `g` to `K` lies in the inertia group of `w`, which is trivial
  have hτ : (g : Gal(Ω/F)).restrictNormal K ∈ w.inertia Gal(K/F) := by
    rw [Ideal.mem_inertia]
    intro y
    have h := (ValuationSubring.mem_inertiaSubgroup_iff_sub_mem_maximalIdeal A g).1 hg
      ⟨_, hA.algebraMap_mem y⟩
    refine (hA.algebraMap_mem_nonunits_iff _).1 ?_
    rw [← ValuationSubring.coe_mem_nonunits_iff] at h
    simpa [IsScalarTower.algebraMap_apply (𝓞 K) K Ω, AlgEquiv.restrictNormal_commutes] using h
  rwa [(Ideal.isUnramifiedAt_iff_inertia_eq_bot (K := F) w).1 hw, Subgroup.mem_bot] at hτ

end ValuationSubring.IsCenteredAt

namespace NumberField.IsCMField

variable {K Ω : Type*} [Field K] [NumberField K] [IsCMField K] [Field Ω] [Algebra K Ω]

variable (K Ω) in
/-- For `Ω` normal over `K⁺`, the image of `Gal(Ω/K)` in `Gal(Ω/K⁺)` has index `2`. -/
theorem index_range_restrictScalarsHom_eq_two [Normal (maximalRealSubfield K) Ω] :
    (AlgEquiv.restrictScalarsHom (maximalRealSubfield K) :
      Gal(Ω/K) →* Gal(Ω/maximalRealSubfield K)).range.index = 2 := by
  rw [AlgEquiv.index_range_restrictScalarsHom, Algebra.IsQuadraticExtension.finrank_eq_two]

/-- An automorphism of `Ω/K⁺` that does not come from `Gal(Ω/K)` acts on `K` as complex
conjugation. -/
theorem apply_algebraMap_of_notMem_range_restrictScalarsHom
    {σ : Gal(Ω/maximalRealSubfield K)}
    (hσ : σ ∉ (AlgEquiv.restrictScalarsHom (maximalRealSubfield K) :
      Gal(Ω/K) →* Gal(Ω/maximalRealSubfield K)).range) (x : K) :
    σ (algebraMap K Ω x) = algebraMap K Ω (complexConj K x) := by
  rw [AlgEquiv.mem_range_restrictScalarsHom_iff_restrictNormal_eq_one] at hσ
  rw [← AlgEquiv.restrictNormal_commutes σ K x, (eq_one_or_eq_complexConj _).resolve_left hσ]

/-- A complex conjugation of `Ω` over `K⁺` does not come from `Gal(Ω/K)`, as `K` is totally
complex. -/
theorem notMem_range_restrictScalarsHom_of_isConj {ι : Ω →+* ℂ}
    {c : Gal(Ω/maximalRealSubfield K)} (hc : ComplexEmbedding.IsConj ι c) :
    c ∉ (AlgEquiv.restrictScalarsHom (maximalRealSubfield K) :
      Gal(Ω/K) →* Gal(Ω/maximalRealSubfield K)).range := by
  rintro ⟨τ, rfl⟩
  -- `τ` and its restriction of scalars are the same ring automorphism of `Ω`
  have hτ : ComplexEmbedding.IsConj ι τ := hc
  exact (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _))
    (InfinitePlace.isReal_mk_iff.2 hτ.isReal_comp)

variable {ι : Ω →+* ℂ} {c : Gal(Ω/maximalRealSubfield K)}

/-- A complex conjugation of `Ω` over `K⁺` acts on `K` as complex conjugation. -/
theorem apply_algebraMap_of_isConj (hc : ComplexEmbedding.IsConj ι c) (x : K) :
    c (algebraMap K Ω x) = algebraMap K Ω (complexConj K x) :=
  apply_algebraMap_of_notMem_range_restrictScalarsHom
    (notMem_range_restrictScalarsHom_of_isConj hc) x

/-- A complex conjugation of `Ω` over `K⁺` restricts to the complex conjugation of `K`. -/
theorem restrictNormal_eq_complexConj_of_isConj (hc : ComplexEmbedding.IsConj ι c) :
    c.restrictNormal K = complexConj K :=
  AlgEquiv.ext fun x ↦ (algebraMap K Ω).injective <| by
    rw [AlgEquiv.restrictNormal_commutes, apply_algebraMap_of_isConj hc]

end NumberField.IsCMField
