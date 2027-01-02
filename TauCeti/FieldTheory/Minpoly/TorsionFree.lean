/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import TauCeti.Algebra.Polynomial.Degree.Operations

/-!
# Minimal polynomials in torsion-free algebras

Over an integrally closed domain `R`, the minimal polynomial of an integral element of a
torsion-free `R`-algebra divides a polynomial if and only if that polynomial annihilates the
element. The algebra need not be commutative and may have zero divisors or nilpotents. This permits
minimal equations to be used for finite torsion-free algebras without passing to their domain
quotients.

The argument extends the fraction-field comparison in
`minpoly.isIntegrallyClosed_eq_field_fractions`: Gauss's lemma descends the monic minimal
polynomial from a fraction-field algebra, and torsion-freeness makes the localization injective.
In this setting, if an integral element is a root of a polynomial with unit derivative at that
element, the derivative of its minimal polynomial there is also a unit
(`TauCeti.minpoly.isUnit_aeval_derivative_minpoly_of_aeval_eq_zero`).
In particular, scaling an integral element by a nonzero scalar in `R` scales the roots of its
minimal polynomial (`TauCeti.minpoly.isIntegrallyClosed_smul_of_isTorsionFree`). No irreducibility
of the minimal polynomial is asserted.
-/

public section

open Polynomial
open minpoly (monic)
open scoped TensorProduct

namespace TauCeti.minpoly

variable {R S : Type*} [CommRing R] [IsIntegrallyClosed R]
  [Ring S] [Algebra R S]

/-- The minimal polynomial over an integrally closed domain of an integral element commutes
with an injection into an algebra over its fraction field. The target algebra need not be
commutative, a domain, or reduced. -/
theorem isIntegrallyClosed_eq_field_fractions_of_injective
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    {L : Type*} [Ring L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    (φ : S →ₐ[R] L) (hφ : Function.Injective φ) {s : S} (hs : IsIntegral R s) :
    minpoly K (φ s) = (minpoly R s).map (algebraMap R K) := by
  have hs' : IsIntegral K (φ s) := (hs.map φ).tower_top
  have hdvd : minpoly K (φ s) ∣ (minpoly R s).map (algebraMap R K) := minpoly.dvd K (φ s) (by
    rw [aeval_map_algebraMap, aeval_algHom_apply, minpoly.aeval, map_zero])
  -- Gauss's lemma descends the monic factor `minpoly K (φ s)` to a monic `p : R[X]`.
  obtain ⟨p, hp⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd K (monic hs) hdvd
  rw [(monic hs').leadingCoeff, C_1, mul_one] at hp
  have hpm : p.Monic := (IsFractionRing.injective R K).monic_map_iff.mpr (hp ▸ monic hs')
  have hps : Polynomial.aeval s p = 0 := hφ <| by
    rw [map_zero, ← aeval_algHom_apply φ, ← aeval_map_algebraMap K, hp, minpoly.aeval]
  refine (eq_of_monic_of_dvd_of_natDegree_le (monic hs') ((monic hs).map _) hdvd ?_).symm
  rw [← hp, natDegree_map_eq_of_injective (IsFractionRing.injective R K),
    natDegree_map_eq_of_injective (IsFractionRing.injective R K)]
  exact natDegree_le_natDegree (minpoly.min R s hpm hps)

/-- In a torsion-free algebra over an integrally closed domain, the minimal polynomial of an
integral element divides a polynomial if and only if that polynomial annihilates it. The algebra
need not be commutative and may have zero divisors or nilpotents. -/
theorem isIntegrallyClosed_dvd_iff_of_isTorsionFree [IsDomain R] [Module.IsTorsionFree R S]
    {s : S} (hs : IsIntegral R s) {p : R[X]} :
    minpoly R s ∣ p ↔ Polynomial.aeval s p = 0 := by
  let K := FractionRing R
  let L := K ⊗[R] S
  let φ : S →ₐ[R] L := Algebra.TensorProduct.includeRight
  have hφ : Function.Injective φ :=
    (IsLocalizedModule.injective_iff_isRegular (nonZeroDivisors R) (TensorProduct.mk R K S 1)).mpr
      fun c ↦ (isRegular_iff_mem_nonZeroDivisors.mpr c.property).isSMulRegular
  rw [← map_dvd_map (algebraMap R K) (IsFractionRing.injective R K) (monic hs),
    ← isIntegrallyClosed_eq_field_fractions_of_injective K φ hφ hs,
    minpoly.dvd_iff, aeval_map_algebraMap, aeval_algHom_apply, map_eq_zero_iff φ hφ]

/-- Over an integrally closed domain, let `η` be an integral element of a torsion-free ring
algebra. If `η` is a root of a polynomial `f` and `f′(η)` is a unit, then the derivative of
the minimal polynomial of `η` is a unit at `η`. The target ring may be noncommutative. -/
theorem isUnit_aeval_derivative_minpoly_of_aeval_eq_zero {R S : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [Ring S] [Algebra R S] [Module.IsTorsionFree R S]
    {η : S} (hη : IsIntegral R η) {f : R[X]} (h0 : Polynomial.aeval η f = 0)
    (hd : IsUnit (Polynomial.aeval η (derivative f))) :
    IsUnit (Polynomial.aeval η (derivative (minpoly R η))) := by
  obtain ⟨q, hq⟩ := (isIntegrallyClosed_dvd_iff_of_isTorsionFree hη).mpr h0
  rw [hq, derivative_mul] at hd
  simp only [map_add, map_mul, minpoly.aeval, zero_mul, add_zero] at hd
  have hcomm : Commute (aeval η (derivative (minpoly R η))) (aeval η q) :=
    (Commute.all _ _).map (aeval η)
  exact (hcomm.isUnit_mul_iff.mp hd).1

/-- In a torsion-free algebra over an integrally closed domain, if the powers `s ^ j` for `j < m`
of an element `s` are linearly dependent, then the minimal polynomial of `s` has degree less than
`m`. -/
theorem isIntegrallyClosed_natDegree_lt_of_not_linearIndependent [IsDomain R]
    [Module.IsTorsionFree R S] {s : S} {m : ℕ}
    (h : ¬LinearIndependent R fun j : Fin m ↦ s ^ (j : ℕ)) : (minpoly R s).natDegree < m := by
  obtain ⟨g, hg, j, hj⟩ := Fintype.not_linearIndependent_iff.mp h
  by_cases hs : IsIntegral R s
  swap
  · rw [minpoly.eq_zero hs, natDegree_zero]
    exact j.pos
  -- The coefficients `g` of the relation give a nonzero annihilating polynomial of degree `< m`.
  set q : R[X] := ∑ i, C (g i) * X ^ (i : ℕ)
  have hq0 : q ≠ 0 := fun h0 ↦ hj (by
    simpa [q, finsetSum_coeff, coeff_C_mul, coeff_X_pow, Fin.val_inj] using
      congrArg (fun p : R[X] ↦ p.coeff j) h0)
  have hqm : q.natDegree < m := (natDegree_lt_iff_degree_lt hq0).2 (degree_sum_fin_lt g)
  have hq : Polynomial.aeval s q = 0 := by
    simpa [q, Algebra.smul_def] using hg
  exact (natDegree_le_of_dvd ((isIntegrallyClosed_dvd_iff_of_isTorsionFree hs).mpr hq)
    hq0).trans_lt hqm

/-- In a torsion-free algebra over an integrally closed domain, scaling an integral element by a
nonzero scalar `r` scales the roots of its minimal polynomial by `r`. The target algebra need not
be commutative and may have zero divisors or nilpotents. -/
theorem isIntegrallyClosed_smul_of_isTorsionFree [IsDomain R] [Module.IsTorsionFree R S]
    {r : R} (hr : r ≠ 0) {s : S} (hs : IsIntegral R s) :
    minpoly R (r • s) = (minpoly R s).scaleRoots r := by
  have hdvd : minpoly R (r • s) ∣ (minpoly R s).scaleRoots r :=
    (isIntegrallyClosed_dvd_iff_of_isTorsionFree (hs.smul r)).mpr
      (by rw [Algebra.smul_def]; exact scaleRoots_aeval_eq_zero (minpoly.aeval R s))
  set p := (minpoly R (r • s)).comp (C r * X)
  have hp0 : p ≠ 0 :=
    mt (comp_C_mul_X_eq_zero_iff (mem_nonZeroDivisors_of_ne_zero hr)).mp
      (monic (hs.smul r)).ne_zero
  have hp : Polynomial.aeval s p = 0 := by
    rw [aeval_comp, map_mul, aeval_C, aeval_X, ← Algebra.smul_def, minpoly.aeval]
  have hdeg : ((minpoly R s).scaleRoots r).natDegree ≤ (minpoly R (r • s)).natDegree := by
    rw [natDegree_scaleRoots]
    exact (natDegree_le_of_dvd ((isIntegrallyClosed_dvd_iff_of_isTorsionFree hs).mpr hp)
      hp0).trans (natDegree_comp_C_mul_X_le r _)
  exact (eq_of_monic_of_dvd_of_natDegree_le (monic (hs.smul r))
    ((monic_scaleRoots_iff r).mpr (monic hs)) hdvd hdeg).symm

end TauCeti.minpoly
