/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.RingTheory.Valuation.RamificationGroup
public import TauCeti.RingTheory.Valuation.Center
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import TauCeti.FieldTheory.Galois.SquareRoot.Basic
import TauCeti.FieldTheory.Galois.SquareRoot.Character
import TauCeti.RingTheory.DedekindDomain.Prufer
import TauCeti.RingTheory.Valuation.LocalizationAtCenter

/-!
# Local splitting criteria for square roots in decomposition groups

Let `L/K` be a field extension, `A` a valuation subring of `L`, and `c ∈ L` with `c ^ 2 = x ∈ K`.
If `g ∈ A.decompositionSubgroup K` and `A.valuation (1 - x * u ^ 2) < A.valuation 4` for some
`u ∈ K`, then `g c = c`: otherwise `g` swaps `1 + c u` and `1 - c u`, forcing
`A.valuation (1 + c u) = A.valuation (1 - c u)` and `A.valuation 4 ≤ A.valuation (1 - x u ^ 2)`.

## Main results

* `TauCeti.apply_eq_self_of_valuation_sub_mul_sq_lt`: if `c ^ 2 = x` and
  `A.valuation (1 - x * u ^ 2) < A.valuation 4`, every `g ∈ A.decompositionSubgroup K` fixes `c`.
* `TauCeti.apply_eq_self_of_valuation_sub_sq_lt`: Hensel form
  `A.valuation (x - u ^ 2) < A.valuation (4 * u ^ 2)`.
* `TauCeti.decompositionSubgroup_le_fixingSubgroup_adjoin_of_valuation_lt`: the decomposition
  subgroup fixes `K⟮c⟯`.
* `TauCeti.character_eq_one_of_mem_decompositionSubgroup_of_valuation_lt`: the sign character of
  `c` is trivial on `A.decompositionSubgroup K`.
* `TauCeti.valuation_algebraMap_lt_of_mem_pow_of_notMem_pow` and
  `TauCeti.apply_eq_self_of_sub_mul_sq_mem_pow`: Dedekind domain ideal-power specialization.

## Provenance

Adapted from `grh-lean` (`leanprover-community/riemann-hypothesis`, Apache 2.0,
`src/Lib/GaloisRep/Main/QuadraticStep.lean`, `New.apply_sqrt_eq_self_of_mem_pow`), generalized
to arbitrary valued field extensions and Dedekind domains.
-/

public section

open IsDedekindDomain
open scoped Pointwise

namespace TauCeti

section Valuation

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {A : ValuationSubring L}

/-- If `c ^ 2 = x` and `A.valuation (1 - x * u ^ 2) < A.valuation 4`, every
`g ∈ A.decompositionSubgroup K` fixes `c`. -/
theorem apply_eq_self_of_valuation_sub_mul_sq_lt {g : L ≃ₐ[K] L}
    (hg : g ∈ A.decompositionSubgroup K) {c : L} {x u : K} (hc : c ^ 2 = algebraMap K L x)
    (hu : A.valuation (algebraMap K L (1 - x * u ^ 2)) < A.valuation (4 : L)) : g c = c := by
  refine (g.apply_eq_or_eq_neg_of_sq_eq hc).resolve_right fun hneg ↦ hu.not_ge ?_
  let a : L := 1 + c * algebraMap K L u
  let a' : L := 1 - c * algebraMap K L u
  have hga : g a = a' := by simp [a, a', hneg, sub_eq_add_neg]
  have hga' : g a' = a := by simp [a, a', hneg, sub_eq_add_neg]
  have hiff (z : L) : g z ∈ A ↔ z ∈ A := by
    have hstab : g • A = A := hg
    conv_lhs => rw [← hstab]
    simp [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
  have hequiv : (A.valuation.comap g.toRingHom).IsEquiv A.valuation :=
    Valuation.isEquiv_iff_val_le_one.mpr fun {z} ↦ by
      simp only [Valuation.comap_apply, ValuationSubring.valuation_le_one_iff]; exact hiff z
  have hswap : A.valuation a' ≤ A.valuation a ↔ A.valuation a ≤ A.valuation a' := by
    simpa [Valuation.comap_apply, hga, hga'] using hequiv a a'
  have hval : A.valuation a' = A.valuation a :=
    (le_total (A.valuation a') (A.valuation a)).elim
      (fun h ↦ le_antisymm h (hswap.mp h)) (fun h ↦ le_antisymm (hswap.mpr h) h)
  have htwo : A.valuation (a' + a) ≤ A.valuation a := A.valuation.map_add_le hval.le le_rfl
  have hsum : (4 : L) = (a' + a) * (a' + a) := by simp only [a, a']; ring
  have hprod : algebraMap K L (1 - x * u ^ 2) = a * a' := by
    simp only [a, a', map_sub, map_one, map_mul, map_pow, ← hc]; ring
  rw [hsum, hprod, map_mul, map_mul, hval]; exact mul_le_mul' htwo htwo

/-- Hensel form: if `c ^ 2 = x` and `A.valuation (x - u ^ 2) < A.valuation (4 * u ^ 2)`, every
`g ∈ A.decompositionSubgroup K` fixes `c`. -/
theorem apply_eq_self_of_valuation_sub_sq_lt {g : L ≃ₐ[K] L}
    (hg : g ∈ A.decompositionSubgroup K) {c : L} {x u : K} (hc : c ^ 2 = algebraMap K L x)
    (hu : A.valuation (algebraMap K L (x - u ^ 2)) < A.valuation (4 * algebraMap K L (u ^ 2))) :
    g c = c := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  refine apply_eq_self_of_valuation_sub_mul_sq_lt hg hc (u := u⁻¹) ?_
  have h1 : (1 - x * u⁻¹ ^ 2 : K) * u ^ 2 = -(x - u ^ 2) := by field_simp; ring
  have hpos : (0 : A.ValueGroup) < A.valuation (algebraMap K L (u ^ 2)) := by
    rw [Valuation.pos_iff, map_ne_zero, pow_ne_zero_iff two_ne_zero]; exact hu0
  rwa [← mul_lt_mul_iff_left₀ hpos, ← map_mul, ← map_mul, h1, map_neg, Valuation.map_neg, ← map_mul]

/-- `A.decompositionSubgroup K` fixes `K⟮c⟯` under the valuation criterion. -/
theorem decompositionSubgroup_le_fixingSubgroup_adjoin_of_valuation_lt {c : L} {x u : K}
    (hc : c ^ 2 = algebraMap K L x)
    (hu : A.valuation (algebraMap K L (1 - x * u ^ 2)) < A.valuation (4 : L)) :
    A.decompositionSubgroup K ≤ (IntermediateField.adjoin K {c}).fixingSubgroup := by
  rw [← IntermediateField.le_fixedField_iff_le_fixingSubgroup,
    IntermediateField.adjoin_simple_le_iff, IntermediateField.mem_fixedField_iff]
  exact fun g hg ↦ apply_eq_self_of_valuation_sub_mul_sq_lt hg hc hu

/-- The sign character of `c` is trivial on `A.decompositionSubgroup K` under the valuation
criterion. -/
theorem character_eq_one_of_mem_decompositionSubgroup_of_valuation_lt {c : L} (hc0 : c ≠ 0)
    {x u : K} (hc : c ^ 2 = algebraMap K L x)
    (hu : A.valuation (algebraMap K L (1 - x * u ^ 2)) < A.valuation (4 : L))
    {η : (L ≃ₐ[K] L) → ℤˣ} (hη : ∀ g : L ≃ₐ[K] L, g c = (η g : ℤ) • c)
    {g : L ≃ₐ[K] L} (hg : g ∈ A.decompositionSubgroup K) : η g = 1 := by
  have h4 : (4 : L) = 0 → False := fun h4 ↦ by simp [h4] at hu
  have h2 : (2 : L) ≠ 0 := fun h2 ↦ h4 (by linear_combination 2 * h2)
  exact eq_one_of_apply_eq_zsmul_of_apply_eq_self hc0 h2 (hη g)
    (apply_eq_self_of_valuation_sub_mul_sq_lt hg hc hu)

end Valuation

section DedekindDomain

variable {R K L : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Field L] [Algebra R L] [Algebra K L] [IsScalarTower R K L]
  {v : HeightOneSpectrum R} {A : ValuationSubring L}

include K in
/-- If `A` is centred at `v` of a Dedekind domain `R`, and `a ∈ v ^ k`, `b ∉ v ^ k`, then
`A.valuation a < A.valuation b`. -/
theorem valuation_algebraMap_lt_of_mem_pow_of_notMem_pow (hA : A.IsCenteredAt v.asIdeal)
    {k : ℕ} {a b : R} (ha : a ∈ v.asIdeal ^ k) (hb : b ∉ v.asIdeal ^ k) :
    A.valuation (algebraMap R L a) < A.valuation (algebraMap R L b) := by
  have hnon (y : K) : y ∈ (A.comap (algebraMap K L)).nonunits ↔ algebraMap K L y ∈ A.nonunits := by
    simp only [ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_comap, map_inv₀,
      map_eq_zero]
  have hA_comap : (A.comap (algebraMap K L)).IsCenteredAt v.asIdeal :=
    ⟨fun r ↦ by simpa [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply R K L] using
        hA.algebraMap_mem r,
      fun r ↦ (hnon _).trans (by
        rw [← IsScalarTower.algebraMap_apply R K L]; exact hA.algebraMap_mem_nonunits_iff r)⟩
  have hcomap_eq : A.comap (algebraMap K L) = (v.valuation K).valuationSubring := by
    rw [← HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring,
      ← v.valuationSubringAtPrime_asIdeal (L := K)]
    exact hA_comap.eq_valuationSubringAtPrime
  have hb0 : b ≠ 0 := fun h ↦ hb (h ▸ Ideal.zero_mem _)
  have hbK : algebraMap R K b ≠ 0 :=
    mt (map_eq_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mp hb0
  have hdiv_lt : v.valuation K (algebraMap R K a / algebraMap R K b) < 1 := by
    rw [map_div₀, div_lt_one₀ (pos_iff_ne_zero.mpr ((v.valuation K).ne_zero_iff.mpr hbK)),
      v.valuation_of_algebraMap, v.valuation_of_algebraMap]
    exact lt_of_le_of_lt ((v.intValuation_le_pow_iff_mem a k).mpr ha)
      (lt_of_not_ge fun h ↦ hb ((v.intValuation_le_pow_iff_mem b k).mp h))
  have hmem : algebraMap R K a / algebraMap R K b ∈ (v.valuation K).valuationSubring.nonunits := by
    rw [ValuationSubring.mem_nonunits_iff_or]
    by_cases ha0 : a = 0
    · exact Or.inl (by simp [ha0])
    · refine Or.inr fun hinv ↦ hdiv_lt.not_ge ((inv_le_one₀ (pos_iff_ne_zero.mpr
        ((v.valuation K).ne_zero_iff.mpr (div_ne_zero
          (mt (map_eq_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mp ha0) hbK)))).mp
        (by rw [← map_inv₀]; exact hinv))
  rw [← hcomap_eq, hnon, ValuationSubring.mem_nonunits_iff] at hmem
  have hbL : algebraMap R L b ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply R K L]; exact (map_ne_zero _).mpr hbK
  rwa [map_div₀, ← IsScalarTower.algebraMap_apply R K L, ← IsScalarTower.algebraMap_apply R K L,
    map_div₀, div_lt_one₀ (pos_iff_ne_zero.mpr (A.valuation.ne_zero_iff.mpr hbL))] at hmem

/-- **Local splitting criterion over a Dedekind domain**: if `A` is centred at `v`, `4 ∉ v ^ k`,
`c ^ 2 = x`, and `1 - x * u ^ 2 ∈ v ^ k`, every `g ∈ A.decompositionSubgroup K` fixes `c`. -/
theorem apply_eq_self_of_sub_mul_sq_mem_pow (hA : A.IsCenteredAt v.asIdeal) {k : ℕ}
    (hk : (4 : R) ∉ v.asIdeal ^ k) {g : L ≃ₐ[K] L} (hg : g ∈ A.decompositionSubgroup K)
    {c : L} {x u : R} (hc : c ^ 2 = algebraMap R L x) (hu : 1 - x * u ^ 2 ∈ v.asIdeal ^ k) :
    g c = c := by
  refine apply_eq_self_of_valuation_sub_mul_sq_lt hg (x := algebraMap R K x) (u := algebraMap R K u)
    (by rwa [← IsScalarTower.algebraMap_apply R K L]) ?_
  simpa [IsScalarTower.algebraMap_apply R K L, map_ofNat] using
    valuation_algebraMap_lt_of_mem_pow_of_notMem_pow (K := K) hA hu hk

end DedekindDomain

end TauCeti
