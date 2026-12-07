/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Minpoly.Field

/-!
# Base change of irreducible polynomials along coprime-degree field extensions

For an arbitrary finite field extension `k ⊆ k'` and an irreducible polynomial `P ∈ k[X]` whose
degree is coprime to `[k' : k]`, the tower law forces `[k'(x) : k'] = deg P` for any root `x` of
`P` in an extension field `K` of `k'`:
* `P.map (algebraMap k k') = minpoly k' x` when `P` is monic
  (`Irreducible.map_eq_minpoly_of_coprime_finrank`);
* `P.map (algebraMap k k')` remains irreducible (`Irreducible.map_of_coprime_finrank`).

We also record the elementary tower helpers `Polynomial.isIntegral_of_aeval_eq_zero_of_ne_zero`
and `Polynomial.irreducible_minpoly_of_aeval_eq_zero_of_ne_zero` for any nonzero `P ∈ k[X]`.

## Main results

* `Polynomial.isIntegral_of_aeval_eq_zero_of_ne_zero`: a root of a nonzero `P ∈ k[X]` in `K` is
  integral over any intermediate field `k'`.
* `Polynomial.irreducible_minpoly_of_aeval_eq_zero_of_ne_zero`: its `k'`-minimal polynomial is
  irreducible.
* `Irreducible.map_eq_minpoly_of_coprime_finrank`: for monic irreducible `P ∈ k[X]` with
  `Nat.Coprime P.natDegree (Module.finrank k k')`, `P.map (algebraMap k k') = minpoly k' x`.
* `Irreducible.map_of_coprime_finrank`: `P.map (algebraMap k k')` remains irreducible when
  `Nat.Coprime P.natDegree (Module.finrank k k')`.
-/

public section

open Polynomial

section Tower

variable {k k' K : Type*} [Field k] [Field k'] [Algebra k k']
  [Field K] [Algebra k K] [Algebra k' K] [IsScalarTower k k' K]

/-- A root `x ∈ K` of a nonzero polynomial `P ∈ k[X]` is integral over `k'`. -/
theorem Polynomial.isIntegral_of_aeval_eq_zero_of_ne_zero {P : k[X]} (hP : P ≠ 0) {x : K}
    (hx : aeval x P = 0) : IsIntegral k' x :=
  IsIntegral.tower_top (R := k) (IsAlgebraic.isIntegral ⟨P, hP, hx⟩)

/-- A root `x ∈ K` of a nonzero polynomial `P ∈ k[X]` has irreducible `k'`-minimal polynomial. -/
theorem Polynomial.irreducible_minpoly_of_aeval_eq_zero_of_ne_zero {P : k[X]} (hP : P ≠ 0) {x : K}
    (hx : aeval x P = 0) : Irreducible (minpoly k' x) :=
  minpoly.irreducible (Polynomial.isIntegral_of_aeval_eq_zero_of_ne_zero hP hx)

end Tower

namespace Irreducible

variable {k k' K : Type*} [Field k] [Field k'] [Algebra k k']
  [Field K] [Algebra k K] [Algebra k' K] [IsScalarTower k k' K]

/-- Over an arbitrary finite field extension `k'/k`, if `deg P` is coprime to `[k' : k]`, then a
monic irreducible `P ∈ k[X]` with root `x ∈ K` remains the `k'`-minimal polynomial of `x`. -/
theorem map_eq_minpoly_of_coprime_finrank [Module.Finite k k'] {P : k[X]} (hP : Irreducible P)
    (hPm : P.Monic) (hcop : Nat.Coprime P.natDegree (Module.finrank k k')) {x : K}
    (hx : aeval x P = 0) :
    P.map (algebraMap k k') = minpoly k' x := by
  have hx_k : IsIntegral k x := IsAlgebraic.isIntegral ⟨P, hP.ne_zero, hx⟩
  have hx_k' : IsIntegral k' x := Polynomial.isIntegral_of_aeval_eq_zero_of_ne_zero hP.ne_zero hx
  have hmin_k : minpoly k x = P := (minpoly.eq_of_irreducible_of_monic hP hx hPm).symm
  set E : IntermediateField k' K := IntermediateField.adjoin k' {x}
  set F : IntermediateField k K := IntermediateField.adjoin k {x}
  have hle : F ≤ E.restrictScalars k :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
      (IntermediateField.subset_adjoin k' {x} (Set.mem_singleton x)))
  have : Module.Finite k' E := IntermediateField.adjoin.finiteDimensional hx_k'
  have : Module.Finite k E := Module.Finite.trans k' E
  have hdvd_tower : Module.finrank k F ∣ Module.finrank k E := by
    let e : F →ₐ[k] E := Subalgebra.inclusion hle
    let : Algebra F E := e.toRingHom.toAlgebra
    have : IsScalarTower k F E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    exact ⟨Module.finrank F E, (Module.finrank_mul_finrank k F E).symm⟩
  have hdeg_dvd : P.natDegree ∣ (minpoly k' x).natDegree := by
    rw [IntermediateField.adjoin.finrank hx_k, hmin_k, ← Module.finrank_mul_finrank k k' E,
      IntermediateField.adjoin.finrank hx_k'] at hdvd_tower
    exact hcop.dvd_of_dvd_mul_left hdvd_tower
  have hdvd_poly : minpoly k' x ∣ P.map (algebraMap k k') :=
    minpoly.dvd k' x (by rwa [aeval_map_algebraMap])
  have hdeg_ge : (P.map (algebraMap k k')).natDegree ≤ (minpoly k' x).natDegree := by
    rw [natDegree_map_eq_of_injective (algebraMap k k').injective]
    exact Nat.le_of_dvd (minpoly.natDegree_pos hx_k') hdeg_dvd
  exact eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hx_k') (hPm.map _) hdvd_poly hdeg_ge

/-- An irreducible polynomial `P ∈ k[X]` remains irreducible over an arbitrary finite extension
`k'/k` whenever `Nat.Coprime P.natDegree (Module.finrank k k')`. -/
theorem map_of_coprime_finrank [Module.Finite k k'] {P : k[X]} (hP : Irreducible P)
    (hcop : Nat.Coprime P.natDegree (Module.finrank k k')) :
    Irreducible (P.map (algebraMap k k')) := by
  have hQ_irr : Irreducible (P * C P.leadingCoeff⁻¹) := irreducible_mul_leadingCoeff_inv.mpr hP
  have hQ_deg : (P * C P.leadingCoeff⁻¹).natDegree = P.natDegree :=
    natDegree_mul_leadingCoeff_inv P hP.ne_zero
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure k')
    (P * C P.leadingCoeff⁻¹)
    (by simp [degree_eq_natDegree hQ_irr.ne_zero, hQ_deg, hP.natDegree_pos.ne'])
  have hmap := hQ_irr.map_eq_minpoly_of_coprime_finrank (k' := k')
    (monic_mul_leadingCoeff_inv hP.ne_zero) (by rwa [hQ_deg]) hx
  have hirr : Irreducible ((P * C P.leadingCoeff⁻¹).map (algebraMap k k')) := by
    rw [hmap]
    exact Polynomial.irreducible_minpoly_of_aeval_eq_zero_of_ne_zero hQ_irr.ne_zero hx
  have hu : IsUnit (C P.leadingCoeff⁻¹) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hP.ne_zero)))
  exact ((associated_mul_unit_right P _ hu).symm.map (mapRingHom (algebraMap k k'))).irreducible
    hirr

end Irreducible
