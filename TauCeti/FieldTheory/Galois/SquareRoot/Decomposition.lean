/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Valuation.RamificationGroup
public import TauCeti.RingTheory.Valuation.Center
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import TauCeti.FieldTheory.Galois.SquareRoot.Basic
import TauCeti.FieldTheory.Galois.SquareRoot.Character
import TauCeti.FieldTheory.Galois.SquareRoot.Valuation
import TauCeti.RingTheory.DedekindDomain.Prufer
import TauCeti.RingTheory.Valuation.Ramification.Group

/-!
# Local splitting criteria for square roots in decomposition groups

Let `L/K` be a field extension, `A` a valuation subring of `L`, and `c ∈ L` with `c ^ 2 = x ∈ K`.
If `g ∈ A.decompositionSubgroup K` and `A.valuation (1 - x * u ^ 2) < A.valuation 4` for some
`u ∈ K`, then `g c = c`: otherwise `g` swaps `1 + c u` and `1 - c u`, forcing
`A.valuation (1 + c u) = A.valuation (1 - c u)` and `A.valuation 4 ≤ A.valuation (1 - x u ^ 2)`.

## Main results

* `TauCeti.apply_eq_self_of_valuation_one_sub_mul_sq_lt`: if `c ^ 2 = x` and
  `A.valuation (1 - x * u ^ 2) < A.valuation 4`, every `g ∈ A.decompositionSubgroup K` fixes `c`.
* `TauCeti.apply_eq_self_of_valuation_sub_sq_lt`: Hensel form
  `A.valuation (x - u ^ 2) < A.valuation (4 * u ^ 2)`.
* `TauCeti.decompositionSubgroup_le_fixingSubgroup_adjoin_of_valuation_lt`: the decomposition
  subgroup fixes `K⟮c⟯`.
* `TauCeti.eq_one_of_apply_eq_zsmul_of_valuation_lt_of_mem_decompositionSubgroup`: the sign
  character of `c` is trivial on `A.decompositionSubgroup K` under the valuation criterion.
* `TauCeti.apply_eq_self_of_one_sub_mul_sq_mem_pow`: Dedekind domain ideal-power specialization.

## Provenance

Adapted from `grh-lean` (`leanprover-community/riemann-hypothesis`, Apache 2.0,
`src/Lib/GaloisRep/Main/QuadraticStep.lean`, `New.apply_sqrt_eq_self_of_mem_pow`), generalized
to arbitrary valued field extensions and Dedekind domains.
-/

public section

open IsDedekindDomain

namespace TauCeti

section Valuation

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {A : ValuationSubring L}

/-- If `c ^ 2 = x` and `A.valuation (1 - x * u ^ 2) < A.valuation 4`, every
`g ∈ A.decompositionSubgroup K` fixes `c`. -/
theorem apply_eq_self_of_valuation_one_sub_mul_sq_lt {g : L ≃ₐ[K] L}
    (hg : g ∈ A.decompositionSubgroup K) {c : L} {x u : K} (hc : c ^ 2 = algebraMap K L x)
    (hu : A.valuation (algebraMap K L (1 - x * u ^ 2)) < A.valuation (4 : L)) : g c = c := by
  have hv : (A.valuation.comap (g : L →+* L)).IsEquiv A.valuation :=
    fun a b ↦ A.valuation_apply_le_apply_iff_of_mem_decompositionSubgroup hg a b
  exact A.valuation.apply_eq_self_of_one_sub_mul_sq_lt hv
    (by simp [hc]) (g.commutes u) (by simpa [hc] using hu)

/-- Hensel form: if `c ^ 2 = x` and `A.valuation (x - u ^ 2) < A.valuation (4 * u ^ 2)`, every
`g ∈ A.decompositionSubgroup K` fixes `c`. -/
theorem apply_eq_self_of_valuation_sub_sq_lt {g : L ≃ₐ[K] L}
    (hg : g ∈ A.decompositionSubgroup K) {c : L} {x u : K} (hc : c ^ 2 = algebraMap K L x)
    (hu : A.valuation (algebraMap K L (x - u ^ 2)) < A.valuation (4 * algebraMap K L (u ^ 2))) :
    g c = c := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  refine apply_eq_self_of_valuation_one_sub_mul_sq_lt hg hc (u := u⁻¹) ?_
  have h1 : (1 - x * u⁻¹ ^ 2 : K) * u ^ 2 = -(x - u ^ 2) := by field_simp; ring
  have hlhs : A.valuation (algebraMap K L (1 - x * u⁻¹ ^ 2)) *
      A.valuation (algebraMap K L (u ^ 2)) = A.valuation (algebraMap K L (x - u ^ 2)) := by
    rw [← map_mul, ← map_mul, h1, map_neg, Valuation.map_neg]
  have hrhs : A.valuation (4 : L) * A.valuation (algebraMap K L (u ^ 2)) =
      A.valuation (4 * algebraMap K L (u ^ 2)) := (map_mul _ _ _).symm
  exact lt_of_mul_lt_mul_right' (hlhs.trans_lt (hu.trans_eq hrhs.symm))

/-- `A.decompositionSubgroup K` fixes `K⟮c⟯` under the valuation criterion. -/
theorem decompositionSubgroup_le_fixingSubgroup_adjoin_of_valuation_lt {c : L} {x u : K}
    (hc : c ^ 2 = algebraMap K L x)
    (hu : A.valuation (algebraMap K L (1 - x * u ^ 2)) < A.valuation (4 : L)) :
    A.decompositionSubgroup K ≤ (IntermediateField.adjoin K {c}).fixingSubgroup := by
  rw [← IntermediateField.le_fixedField_iff_le_fixingSubgroup,
    IntermediateField.adjoin_simple_le_iff, IntermediateField.mem_fixedField_iff]
  exact fun g hg ↦ apply_eq_self_of_valuation_one_sub_mul_sq_lt hg hc hu

/-- The sign character of `c` is trivial on `A.decompositionSubgroup K` under the valuation
criterion. -/
theorem eq_one_of_apply_eq_zsmul_of_valuation_lt_of_mem_decompositionSubgroup {c : L} (hc0 : c ≠ 0)
    {x u : K} (hc : c ^ 2 = algebraMap K L x)
    (hu : A.valuation (algebraMap K L (1 - x * u ^ 2)) < A.valuation (4 : L))
    {η : (L ≃ₐ[K] L) → ℤˣ} (hη : ∀ g : L ≃ₐ[K] L, g c = (η g : ℤ) • c)
    {g : L ≃ₐ[K] L} (hg : g ∈ A.decompositionSubgroup K) : η g = 1 := by
  have h4 : (4 : L) = 0 → False := fun h4 ↦ by simp [h4] at hu
  have h2 : (2 : L) ≠ 0 := fun h2 ↦ h4 (by linear_combination 2 * h2)
  exact eq_one_of_apply_eq_zsmul_of_apply_eq_self hc0 h2 (hη g)
    (apply_eq_self_of_valuation_one_sub_mul_sq_lt hg hc hu)

end Valuation

section DedekindDomain

variable {R K L : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Field L] [Algebra R L] [Algebra K L] [IsScalarTower R K L]
  {v : HeightOneSpectrum R} {A : ValuationSubring L}

/-- **Local splitting criterion over a Dedekind domain**: if `A` is centred at `v`, `4 ∉ v ^ k`,
`c ^ 2 = x`, and `1 - x * u ^ 2 ∈ v ^ k`, every `g ∈ A.decompositionSubgroup K` fixes `c`. -/
theorem apply_eq_self_of_one_sub_mul_sq_mem_pow (hA : A.IsCenteredAt v.asIdeal) {k : ℕ}
    (hk : (4 : R) ∉ v.asIdeal ^ k) {g : L ≃ₐ[K] L} (hg : g ∈ A.decompositionSubgroup K)
    {c : L} {x u : R} (hc : c ^ 2 = algebraMap R L x) (hu : 1 - x * u ^ 2 ∈ v.asIdeal ^ k) :
    g c = c := by
  have hinj : Function.Injective (algebraMap R L) :=
    IsScalarTower.algebraMap_eq R K L ▸
      (algebraMap K L).injective.comp (IsFractionRing.injective R K)
  refine apply_eq_self_of_valuation_one_sub_mul_sq_lt hg (x := algebraMap R K x)
    (u := algebraMap R K u) (by rwa [← IsScalarTower.algebraMap_apply R K L]) ?_
  simpa [IsScalarTower.algebraMap_apply R K L, map_ofNat] using
    hA.valuation_algebraMap_lt_of_mem_pow_of_notMem_pow hinj hu hk

end DedekindDomain

end TauCeti
