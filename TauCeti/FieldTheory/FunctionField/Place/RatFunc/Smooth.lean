/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Residue
public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.RingTheory.Smooth.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic

/-!
# Smoothness of the valuation rings of a rational function field

Let `k` be a formally smooth algebra over a ring `K`, for instance a field extension of a perfect
field `K`. The valuation ring of `k(t)` at an irreducible polynomial `π` is the localization of
`k[t]` at `(π)`, so it is formally smooth over `K` as well, and essentially of finite type if `k`
is. Its module of differentials is then projective, and finite in the second case.

## Main results

* `TauCeti.Place.exists_algebra_valuationSubring_adicOfIrreducible`: the `K`-algebra structure of
  the valuation ring at `π`, its smoothness and its finiteness.
-/

public section

open Polynomial

namespace TauCeti.Place

/-- Let `k` be a formally smooth `K`-algebra and `π ∈ k[t]` irreducible. The valuation ring `𝒪_π` of
`k(t)` is a formally smooth `K`-algebra, essentially of finite type if `k` is, and its residue field
is `k[t]/(π)` as a `K`-algebra. -/
theorem exists_algebra_valuationSubring_adicOfIrreducible (K : Type*) {k : Type*}
    [CommRing K] [Field k] [Algebra K k] [Algebra.FormallySmooth K k] {π : k[X]}
    (hi : Irreducible π) :
    ∃ (_ : Algebra K (adicOfIrreducible hi).valuation.valuationSubring)
      (_ : IsScalarTower K (adicOfIrreducible hi).valuation.valuationSubring (RatFunc k)),
      Algebra.FormallySmooth K (adicOfIrreducible hi).valuation.valuationSubring ∧
      (Algebra.EssFiniteType K k →
        Algebra.EssFiniteType K (adicOfIrreducible hi).valuation.valuationSubring) ∧
      ∀ r : K, adicOfIrreducibleResidueFieldEquivQuotient hi (algebraMap K _ r) =
        algebraMap K _ r := by
  set v := (adicOfIrreducible hi).valuation
  let _ : Algebra k[X] v.valuationSubring :=
    ((algebraMap k[X] (RatFunc k)).codRestrict v.valuationSubring fun a ↦
      integers_def (adicOfIrreducible hi) ▸
        algebraMap_mem_integers_adicOfIrreducible hi a).toAlgebra
  have : IsScalarTower k[X] v.valuationSubring (RatFunc k) := .of_algebraMap_eq fun _ ↦ rfl
  let _ : Algebra K v.valuationSubring :=
    ((algebraMap k[X] v.valuationSubring).comp (algebraMap K k[X])).toAlgebra
  have : IsScalarTower K k[X] v.valuationSubring := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K v.valuationSubring (RatFunc k) :=
    .of_algebraMap_eq fun r ↦ IsScalarTower.algebraMap_apply K k[X] (RatFunc k) r
  -- The valuation ring is a localization of `k[t]`.
  let M := (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hi).asIdeal.primeCompl
  have : IsLocalization M v.valuationSubring :=
    IsDedekindDomain.HeightOneSpectrum.isLocalization_of_eq_valuationSubring (K := RatFunc k)
      (.ofIrreducible hi) (by simp only [v, valuation_adicOfIrreducible])
  refine ⟨inferInstance, inferInstance, ?_, fun _ ↦ ?_, fun r ↦ ?_⟩
  · have := Algebra.FormallySmooth.of_isLocalization (Rₘ := v.valuationSubring) M
    have := Algebra.FormallySmooth.comp K k k[X]
    exact Algebra.FormallySmooth.comp K k[X] v.valuationSubring
  · have := Algebra.EssFiniteType.of_isLocalization v.valuationSubring M
    have := Algebra.EssFiniteType.comp K k k[X]
    exact Algebra.EssFiniteType.comp K k[X] v.valuationSubring
  · have h : algebraMap K (IsLocalRing.ResidueField v.valuationSubring) r =
        IsLocalRing.residue _ ⟨algebraMap k[X] (RatFunc k) (algebraMap K k[X] r),
          (algebraMap k[X] v.valuationSubring (algebraMap K k[X] r)).property⟩ := by
      rw [IsScalarTower.algebraMap_apply K v.valuationSubring,
        IsLocalRing.ResidueField.algebraMap_eq]
      refine congrArg _ (Subtype.ext ?_)
      simp only [← ValuationSubring.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    rw [h, adicOfIrreducibleResidueFieldEquivQuotient_residue,
      ← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_apply]

end TauCeti.Place
