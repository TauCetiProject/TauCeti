/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.IntermediateField.Algebraic

/-!
# Base change of irreducible polynomials along coprime-degree field extensions

For an arbitrary field extension `k ⊆ k'` and an irreducible polynomial `P ∈ k[X]` whose degree is
coprime to `[k' : k]`, the tower law (in the finite case) or degree-one irreducibility (in the
infinite case, where `[k' : k] = 0` forces `deg P = 1`) implies:
* `P.map (algebraMap k k') = minpoly k' x` when `P` is monic
  (`Irreducible.map_eq_minpoly_of_coprime_finrank`);
* `P.map (algebraMap k k')` remains irreducible (`Irreducible.map_of_coprime_finrank`).

## Main results

* `Polynomial.isIntegral_tower_top_of_aeval_eq_zero`: a root in `K` of a nonzero polynomial over
  `k` is integral over any intermediate field `k'`.
* `Polynomial.isIntegral_of_aeval_eq_zero`: a root of a nonzero polynomial over a field integral
  over `ℤ`, such as a finite field, is integral over every commutative ring acting on the algebra
  containing the root.
* `Polynomial.irreducible_minpoly_of_aeval_eq_zero`: the minimal polynomial over `k'` of a root in
  `K` of a nonzero polynomial over `k` is irreducible.
* `Irreducible.map_eq_minpoly_of_coprime_finrank`: for monic irreducible `P ∈ k[X]` with
  `Nat.Coprime P.natDegree (Module.finrank k k')`, `P.map (algebraMap k k') = minpoly k' x`.
* `Irreducible.map_of_coprime_finrank`: `P.map (algebraMap k k')` remains irreducible when
  `Nat.Coprime P.natDegree (Module.finrank k k')`.
-/

public section

open Polynomial

namespace Polynomial

/-- A root in `K` of a nonzero polynomial over `k` is integral over any intermediate field `k'`
in a scalar tower `k ⊆ k' ⊆ K`. -/
theorem isIntegral_tower_top_of_aeval_eq_zero {k k' K : Type*} [Field k] [Field k'] [Ring K]
    [Algebra k k'] [Algebra k K] [Algebra k' K] [IsScalarTower k k' K]
    {P : k[X]} (hP : P ≠ 0) {x : K} (hx : aeval x P = 0) :
    IsIntegral k' x :=
  (IsAlgebraic.tower_top k' ⟨P, hP, hx⟩).isIntegral

/-- A root of a nonzero polynomial over a field `k` that is integral over `ℤ`, such as a finite
field, is integral over every commutative ring acting on the algebra containing the root. -/
theorem isIntegral_of_aeval_eq_zero {k K : Type*} [Field k] [Algebra.IsIntegral ℤ k] [Ring K]
    [Algebra k K] {P : k[X]} (hP : P ≠ 0) (R : Type*) [CommRing R] [Algebra R K] {x : K}
    (hx : aeval x P = 0) : IsIntegral R x :=
  (isIntegral_trans (R := ℤ) (A := k) x (IsAlgebraic.isIntegral ⟨P, hP, hx⟩)).tower_top

/-- The minimal polynomial over `k'` of a root in a domain `K` of a nonzero polynomial over `k`
is irreducible. -/
theorem irreducible_minpoly_of_aeval_eq_zero {k k' K : Type*} [Field k] [Field k'] [Ring K]
    [IsDomain K] [Algebra k k'] [Algebra k K] [Algebra k' K] [IsScalarTower k k' K]
    {P : k[X]} (hP : P ≠ 0) {x : K} (hx : aeval x P = 0) :
    Irreducible (minpoly k' x) :=
  minpoly.irreducible (isIntegral_tower_top_of_aeval_eq_zero hP hx)

end Polynomial

namespace Irreducible

variable {k k' K : Type*} [Field k] [Field k'] [Algebra k k']
  [Field K] [Algebra k K] [Algebra k' K] [IsScalarTower k k' K]

/-- Over an arbitrary field extension `k'/k`, if `deg P` is coprime to `[k' : k]`, then a monic
irreducible `P ∈ k[X]` with root `x ∈ K` remains the `k'`-minimal polynomial of `x`. -/
theorem map_eq_minpoly_of_coprime_finrank {P : k[X]} (hP : Irreducible P)
    (hPm : P.Monic) (hcop : Nat.Coprime P.natDegree (Module.finrank k k')) {x : K}
    (hx : aeval x P = 0) :
    P.map (algebraMap k k') = minpoly k' x := by
  have hx_k : IsIntegral k x := IsAlgebraic.isIntegral ⟨P, hP.ne_zero, hx⟩
  have hx_k' : IsIntegral k' x := isIntegral_tower_top_of_aeval_eq_zero hP.ne_zero hx
  have hdvd_poly : minpoly k' x ∣ P.map (algebraMap k k') :=
    minpoly.dvd k' x (by rwa [aeval_map_algebraMap])
  have hdeg_ge : (P.map (algebraMap k k')).natDegree ≤ (minpoly k' x).natDegree := by
    rw [natDegree_map_eq_of_injective (algebraMap k k').injective]
    by_cases hfin : Module.Finite k k'
    · have hmin_k : minpoly k x = P := (minpoly.eq_of_irreducible_of_monic hP hx hPm).symm
      set E : IntermediateField k' K := IntermediateField.adjoin k' {x}
      set F : IntermediateField k K := IntermediateField.adjoin k {x}
      have hle : F ≤ E.restrictScalars k :=
        IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
          (IntermediateField.subset_adjoin k' {x} (Set.mem_singleton x)))
      have : Module.Finite k' E := IntermediateField.adjoin.finiteDimensional hx_k'
      have : Module.Finite k E := Module.Finite.trans k' E
      have hdvd_tower : Module.finrank k F ∣ Module.finrank k E :=
        IntermediateField.finrank_dvd_of_le_right hle
      have hdeg_dvd : P.natDegree ∣ (minpoly k' x).natDegree := by
        rw [IntermediateField.adjoin.finrank hx_k, hmin_k, ← Module.finrank_mul_finrank k k' E,
          IntermediateField.adjoin.finrank hx_k'] at hdvd_tower
        exact hcop.dvd_of_dvd_mul_left hdvd_tower
      exact Nat.le_of_dvd (minpoly.natDegree_pos hx_k') hdeg_dvd
    · rw [Module.finrank_of_infinite_dimensional hfin, Nat.coprime_zero_right] at hcop
      rw [hcop]
      exact minpoly.natDegree_pos hx_k'
  exact eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hx_k') (hPm.map _) hdvd_poly hdeg_ge

/-- An irreducible polynomial `P ∈ k[X]` remains irreducible over an arbitrary field extension
`k'/k` whenever `Nat.Coprime P.natDegree (Module.finrank k k')`. -/
theorem map_of_coprime_finrank {P : k[X]} (hP : Irreducible P)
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
    exact irreducible_minpoly_of_aeval_eq_zero hQ_irr.ne_zero hx
  have hu : IsUnit (C P.leadingCoeff⁻¹) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hP.ne_zero)))
  exact ((associated_mul_unit_right P _ hu).symm.map (mapRingHom (algebraMap k k'))).irreducible
    hirr

end Irreducible
