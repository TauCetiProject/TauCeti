/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.NumberTheory.NumberField.ComplexConjugation.Basic

/-!
# The Galois group of a CM field inside that of its maximal real subfield

Let `K` be a CM field, `K⁺` its maximal real subfield and `Ω` a field extension of `K`. Restriction
of scalars embeds `Gal(Ω/K)` in `Gal(Ω/K⁺)`; its image is the subgroup fixing `K`
(`TauCeti.range_restrictScalarsHom_eq_embeddingSubgroup`), and it has index `2` when `Ω/K⁺` is
normal (`NumberField.IsCMField.index_range_restrictScalarsHom_eq_two`). An automorphism of `Ω/K⁺`
outside it acts on `K` as complex conjugation
(`NumberField.IsCMField.apply_algebraMap_of_notMem_range_restrictScalarsHom`). As `K` is totally
complex, no complex conjugation of `Ω` lies in it
(`NumberField.ComplexEmbedding.IsConj.notMem_range_restrictScalarsHom`), so a complex conjugation
`c` of `Ω` is an element along which `AlgEquiv.restrictScalarsRetraction` retracts `Gal(Ω/K⁺)` onto
`Gal(Ω/K)`; it satisfies `c * c = 1` (`ComplexEmbedding.isConj_apply_apply`).

## Provenance

Adapted from the folder `grh` of leanprover-community/riemann-hypothesis at bc0e48a9c6 (Apache
2.0, descended from https://github.com/lsernau/grh-lean), file
`src/New/Congruences/FirstOrder/KummerMaps.lean` (`New.Selmer.index_range_toGalPlus`). There `Ω`
is the algebraic closure of `ℚ` and `K` contains a primitive `5040`-th root of unity; here `Ω` is
any extension of `K`, normal over `K⁺` for the index, and the complex conjugations are Mathlib's
`NumberField.ComplexEmbedding.IsConj`.
-/

public section

namespace NumberField.IsCMField

variable {K Ω : Type*} [Field K] [CharZero K] [IsCMField K] [Field Ω] [Algebra K Ω]

variable (K Ω) in
/-- For `Ω` normal over `K⁺`, the image of `Gal(Ω/K)` in `Gal(Ω/K⁺)` has index `2`. -/
theorem index_range_restrictScalarsHom_eq_two [Normal (maximalRealSubfield K) Ω] :
    (AlgEquiv.restrictScalarsHom (maximalRealSubfield K) :
      Gal(Ω/K) →* Gal(Ω/maximalRealSubfield K)).range.index = 2 := by
  rw [AlgEquiv.index_range_restrictScalarsHom, Algebra.IsQuadraticExtension.finrank_eq_two]

variable [Algebra.IsIntegral ℚ K]

/-- An automorphism of `Ω/K⁺` that does not come from `Gal(Ω/K)` acts on `K` as complex
conjugation. -/
theorem apply_algebraMap_of_notMem_range_restrictScalarsHom
    {σ : Gal(Ω/maximalRealSubfield K)}
    (hσ : σ ∉ (AlgEquiv.restrictScalarsHom (maximalRealSubfield K) :
      Gal(Ω/K) →* Gal(Ω/maximalRealSubfield K)).range) (x : K) :
    σ (algebraMap K Ω x) = algebraMap K Ω (complexConj K x) := by
  rw [AlgEquiv.mem_range_restrictScalarsHom_iff_restrictNormal_eq_one] at hσ
  rw [← AlgEquiv.restrictNormal_commutes σ K x, (eq_one_or_eq_complexConj _).resolve_left hσ]

variable {ι : Ω →+* ℂ} {c : Gal(Ω/maximalRealSubfield K)}

/-- A complex conjugation of `Ω` over `K⁺` acts on `K` as complex conjugation. -/
theorem apply_algebraMap_of_isConj (hc : ComplexEmbedding.IsConj ι c) (x : K) :
    c (algebraMap K Ω x) = algebraMap K Ω (complexConj K x) :=
  apply_algebraMap_of_notMem_range_restrictScalarsHom hc.notMem_range_restrictScalarsHom x

/-- A complex conjugation of `Ω` over `K⁺` restricts to the complex conjugation of `K`. -/
theorem restrictNormal_eq_complexConj_of_isConj (hc : ComplexEmbedding.IsConj ι c) :
    c.restrictNormal K = complexConj K :=
  AlgEquiv.ext fun x ↦ (algebraMap K Ω).injective <| by
    rw [AlgEquiv.restrictNormal_commutes, apply_algebraMap_of_isConj hc]

end NumberField.IsCMField
