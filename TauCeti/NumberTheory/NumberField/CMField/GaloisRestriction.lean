/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.RingTheory.Valuation.RamificationGroup
public import TauCeti.FieldTheory.Galois.Restriction
public import TauCeti.FieldTheory.KrullTopology
public import TauCeti.RingTheory.Valuation.Center
public import Mathlib.RingTheory.Unramified.Locus
import TauCeti.RingTheory.Valuation.Ramification.Group
import TauCeti.RingTheory.Valuation.ValuationSubring
import TauCeti.NumberTheory.NumberField.CMField.Unramified

/-!
# The Galois group of a CM field inside that of its maximal real subfield

Let `K` be a CM field, `K⁺` its maximal real subfield and `Ω` a field extension of `K`. Restriction
of scalars embeds `Gal(Ω/K)` in `Gal(Ω/K⁺)`; its image is the subgroup fixing `K`
(`TauCeti.range_restrictScalarsHom_eq_embeddingSubgroup`).

In any tower `F ⊆ E ⊆ Ω` with `E/F` finite this image is open
(`AlgEquiv.isOpen_range_restrictScalarsHom`), and for `Ω/F` algebraic restriction of scalars is an
open embedding (`AlgEquiv.isOpenEmbedding_restrictScalarsHom`).

For the CM field `K`, the image has index `2` when `Ω/K⁺` is normal
(`NumberField.IsCMField.index_range_restrictScalarsHom_eq_two`). An automorphism of `Ω/K⁺`
outside it acts on `K` as complex conjugation
(`NumberField.IsCMField.apply_algebraMap_of_notMem_range_restrictScalarsHom`). As `K` is totally
complex, no complex conjugation of `Ω` lies in it
(`NumberField.IsCMField.notMem_range_restrictScalarsHom_of_isConj`), while at a place of `Ω` centred
at a prime of `𝓞 K` at which `K/K⁺` is unramified, the inertia group over `K⁺` lies in it
(`NumberField.IsCMField.inertiaSubgroup_le_range_restrictScalarsHom`).

## Provenance

Adapted from the folder `grh` of leanprover-community/riemann-hypothesis at bc0e48a9c6 (Apache
2.0, descended from https://github.com/lsernau/grh-lean), file
`src/New/Congruences/FirstOrder/KummerMaps.lean` (`New.Selmer.isOpenEmbedding_toGalPlus`,
`New.Selmer.index_range_toGalPlus`, `New.Selmer.notMem_range_toGalPlus`,
`New.Selmer.inertiaGroup_le_range_toGalPlus`). There `Ω` is the algebraic closure of `ℚ` and `K`
contains a primitive `5040`-th root of unity; here `Ω` is any extension of `K`, the complex
conjugations are Mathlib's `NumberField.ComplexEmbedding.IsConj`, and the inertia statement is made
at each place at which `K/K⁺` is unramified (`Algebra.IsUnramifiedAt`), which holds at every prime
when `K` contains primitive fourth and seventh roots of unity
(`NumberField.IsCMField.isUnramifiedAt_of_isPrimitiveRoot`).
-/

public noncomputable section


namespace AlgEquiv

variable (F E Ω : Type*) [Field F] [Field E] [Field Ω] [Algebra F E] [Algebra E Ω] [Algebra F Ω]
  [IsScalarTower F E Ω]

/-- In a tower `F ⊆ E ⊆ Ω` with `E/F` finite, the image of `Gal(Ω/E)` in `Gal(Ω/F)` is open. -/
theorem isOpen_range_restrictScalarsHom [FiniteDimensional F E] :
    IsOpen ((AlgEquiv.restrictScalarsHom F : Gal(Ω/E) →* Gal(Ω/F)).range : Set Gal(Ω/F)) := by
  rw [TauCeti.range_restrictScalarsHom_eq_embeddingSubgroup,
    ← TauCeti.stabilizer_toAlgHom_eq_embeddingSubgroup]
  exact AlgHom.stabilizer_isOpen _

/-- In a tower `F ⊆ E ⊆ Ω` with `E/F` finite and `Ω/F` algebraic, restriction of scalars is an
open embedding of `Gal(Ω/E)` in `Gal(Ω/F)`. -/
theorem isOpenEmbedding_restrictScalarsHom [FiniteDimensional F E] [Algebra.IsAlgebraic F Ω] :
    Topology.IsOpenEmbedding (AlgEquiv.restrictScalarsHom F : Gal(Ω/E) →* Gal(Ω/F)) :=
  ⟨isEmbedding_restrictScalarsHom F E Ω, by
    simpa [← MonoidHom.coe_range] using isOpen_range_restrictScalarsHom F E Ω⟩

end AlgEquiv

namespace NumberField.IsCMField

variable {K Ω : Type*} [Field K] [NumberField K] [IsCMField K] [Field Ω] [Algebra K Ω]

variable (K Ω) in
/-- The image of `Gal(Ω/K)` in `Gal(Ω/K⁺)` has index `2`. -/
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
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1
    ((zpowers_complexConj_eq_top (K := K)).symm ▸ Subgroup.mem_top (σ.restrictNormal K))
  have hc : σ.restrictNormal K = complexConj K := by
    rw [← hk, ← zpow_mod_orderOf, orderOf_complexConj] at hσ ⊢
    rcases Int.emod_two_eq_zero_or_one k with h | h <;> simp_all
  rw [← AlgEquiv.restrictNormal_commutes σ K x, hc]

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

/-- **`K/K⁺` is unramified where `Gal(Ω/K)` contains the inertia.** At a place `A` of `Ω` centred at
a prime `w` of `𝓞 K` at which `K/K⁺` is unramified, the inertia group of `A` over `K⁺` lies in the
image of `Gal(Ω/K)`. -/
theorem inertiaSubgroup_le_range_restrictScalarsHom {A : ValuationSubring Ω} {w : Ideal (𝓞 K)}
    [w.IsPrime] (hA : A.IsCenteredAt w)
    (hw : Algebra.IsUnramifiedAt (𝓞 (maximalRealSubfield K)) w) :
    (A.inertiaSubgroup (maximalRealSubfield K)).map
        (A.decompositionSubgroup (maximalRealSubfield K)).subtype ≤
      (AlgEquiv.restrictScalarsHom (maximalRealSubfield K) :
        Gal(Ω/K) →* Gal(Ω/maximalRealSubfield K)).range := by
  rintro _ ⟨g, hg, rfl⟩
  by_contra hσ
  obtain ⟨x, hx⟩ := (isUnramifiedAt_iff_exists_sub_notMem w).1 hw
  have h := (ValuationSubring.mem_inertiaSubgroup_iff_sub_mem_maximalIdeal A g).1 hg
    ⟨_, hA.algebraMap_mem x⟩
  refine hx ((hA.algebraMap_mem_nonunits_iff _).1 ?_)
  have hc : (g : Gal(Ω/maximalRealSubfield K)) (algebraMap K Ω (algebraMap (𝓞 K) K x)) =
      algebraMap K Ω (complexConj K (algebraMap (𝓞 K) K x)) :=
    apply_algebraMap_of_notMem_range_restrictScalarsHom hσ _
  rw [← ValuationSubring.coe_mem_nonunits_iff] at h
  simpa [IsScalarTower.algebraMap_apply (𝓞 K) K Ω, hc, coe_ringOfIntegersComplexConj,
    RingOfIntegers.coe_eq_algebraMap] using h

end NumberField.IsCMField
