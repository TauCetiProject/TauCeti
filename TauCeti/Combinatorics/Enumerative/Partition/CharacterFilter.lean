/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.Combinatorics.Enumerative.Partition.RankCrank
public import TauCeti.Combinatorics.Enumerative.Partition.ResidueCount

import Mathlib.Algebra.Ring.GeomSum

/-!
# Formal character filters for partition statistics

At a root of unity, the Laurent weights of the rank and crank can be grouped into residue fibers.
The finite character filter extracts a count multiplied by the modulus. The multiplied identity
can be mapped to coefficient semirings in which the image of the root is no longer primitive,
including reduction in characteristic dividing the modulus.

The signed-exponent reduction and residue grouping adapt
[Axiom Math's higher Dyson rank formalization](https://github.com/AxiomMath/HigherDyson3/blob/1ac34d8d93279abed3204f7a63e87d8236599346/HigherDyson3/Dyson/ResidueClasses.lean#L75-L109)
(Apache-2.0). Here the grouping is stated on native partition types with an arbitrary statistic,
and the character filter uses the finite geometric-sum identity before scalar change.
-/

public section

open Finset PowerSeries LaurentPolynomial

namespace Nat.Partition

private theorem zpow_eq_pow_zmod_val {A : Type*} [Group A] {t : ℕ} [NeZero t]
    (ζ : A) (hζ : ζ ^ t = 1) (k : ℤ) :
    ζ ^ k = ζ ^ (k : ZMod t).val := by
  let a := (k : ZMod t).val
  have hd : (t : ℤ) ∣ k - a := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by
    simp [a])
  obtain ⟨l, hl⟩ := hd
  have hk : k = (a : ℤ) + (t : ℤ) * l := by omega
  calc
    ζ ^ k = ζ ^ ((a : ℤ) + (t : ℤ) * l) := congrArg (fun x : ℤ ↦ ζ ^ x) hk
    _ = _ := by rw [zpow_add, zpow_mul, zpow_natCast, zpow_natCast, hζ, one_zpow, mul_one]

/-- At a unit of period `t`, signed Laurent weights can be grouped into their residue counts. -/
theorem sum_partitionResidueCount_mul_pow_eq_sum_zpow {S : Type*} [Semiring S] {n t : ℕ}
    [NeZero t] (ζ : Sˣ) (hζ : ζ ^ t = 1) (stat : n.Partition → ℤ) :
    (∑ r : ZMod t, (partitionResidueCount stat t r : S) * (ζ : S) ^ r.val) =
      ∑ p : n.Partition, (↑(ζ ^ stat p) : S) := by
  rw [← sum_fiberwise univ (fun p ↦ (stat p : ZMod t))]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [partitionResidueCount_def, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [zpow_eq_pow_zmod_val ζ hζ, Units.val_pow_eq_pow_val, (mem_filter.1 hp).2]

/-- A rank coefficient evaluated at a root of unity only depends on the rank residue counts. -/
theorem coeff_map_eval₂_rankGenFun_eq_sum_partitionResidueCount {S : Type*} [CommSemiring S]
    {t : ℕ} [NeZero t] (ζ : Sˣ) (hζ : ζ ^ t = 1) (n : ℕ) :
    coeff n (map (LaurentPolynomial.eval₂ (RingHom.id S) ζ) (rankGenFun S)) =
      ∑ r : ZMod t, (partitionResidueCount (rank (n := n)) t r : S) * (ζ : S) ^ r.val := by
  rw [coeff_map, coeff_rankGenFun, map_sum]
  simp_rw [LaurentPolynomial.eval₂_T]
  exact (sum_partitionResidueCount_mul_pow_eq_sum_zpow ζ hζ rank).symm

/-- A crank coefficient evaluated at a root of unity only depends on the crank residue counts. -/
theorem coeff_map_eval₂_crankGenFun_eq_sum_partitionResidueCount {S : Type*} [CommSemiring S]
    {t : ℕ} [NeZero t] (ζ : Sˣ) (hζ : ζ ^ t = 1) (n : ℕ) :
    coeff n (map (LaurentPolynomial.eval₂ (RingHom.id S) ζ) (crankGenFun S)) =
      ∑ r : ZMod t, (partitionResidueCount (crank (n := n)) t r : S) * (ζ : S) ^ r.val := by
  rw [coeff_map, coeff_crankGenFun, map_sum]
  simp_rw [LaurentPolynomial.eval₂_T]
  exact (sum_partitionResidueCount_mul_pow_eq_sum_zpow ζ hζ crank).symm

private theorem sum_zpow_character_eq_indicator {R : Type*} [CommRing R] [NoZeroDivisors R]
    {t : ℕ} (ζ : Rˣ) (hζ : IsPrimitiveRoot (ζ : R) t) (k : ℤ) :
    (∑ j ∈ range t, (↑(ζ ^ (k * (j : ℤ))) : R)) =
      if (k : ZMod t) = 0 then (t : R) else 0 := by
  simp only [zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val]
  let x : R := ↑(ζ ^ k)
  have hζ' := IsPrimitiveRoot.coe_units_iff.mp hζ
  have hx : x = 1 ↔ (k : ZMod t) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ← hζ'.zpow_eq_one_iff_dvd]
    exact ⟨fun h ↦ Units.ext h, fun h ↦ congrArg Units.val h⟩
  have hperiod : x ^ t = 1 := by
    have hu : ζ ^ (k * (t : ℤ)) = 1 := (hζ'.zpow_eq_one_iff_dvd _).mpr (dvd_mul_left _ _)
    simpa only [x, zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg (fun u : Rˣ ↦ (u : R)) hu
  by_cases hk : (k : ZMod t) = 0
  · rw [ite_eq_left hk]
    change ∑ j ∈ range t, x ^ j = (t : R)
    simp [hx.mpr hk]
  · rw [ite_eq_right hk]
    change ∑ j ∈ range t, x ^ j = 0
    have h := geom_sum_mul x t
    rw [hperiod, sub_self] at h
    exact (_root_.mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr (mt hx.mp hk))

private theorem sum_zpow_character_map_eq_indicator {R S : Type*} [CommRing R]
    [NoZeroDivisors R] [Semiring S] (f : R →+* S) {t : ℕ} (ζ : Rˣ)
    (hζ : IsPrimitiveRoot (ζ : R) t) (k : ℤ) :
    let η := Units.map f.toMonoidHom ζ
    (∑ j ∈ range t, (↑(η ^ (k * (j : ℤ))) : S)) =
      if (k : ZMod t) = 0 then (t : S) else 0 := by
  have hc (l : ℤ) : f (↑(ζ ^ l) : R) =
      (↑((Units.map f.toMonoidHom ζ) ^ l) : S) := by
    rw [← map_zpow]
    exact (Units.coe_map f.toMonoidHom _).symm
  have h := congrArg f (sum_zpow_character_eq_indicator ζ hζ k)
  simpa only [map_sum, hc, apply_ite, map_natCast, map_zero] using h

/-- The finite character filter, multiplied by the modulus, for a partition statistic. The root
of unity may be mapped to any target semiring, where it need no longer be primitive. -/
theorem partitionResidueCount_characterFilter {R S : Type*} [CommRing R] [NoZeroDivisors R]
    [Semiring S] (f : R →+* S) {n t : ℕ} (ζ : Rˣ)
    (hζ : IsPrimitiveRoot (ζ : R) t) (stat : n.Partition → ℤ) (r : ZMod t) :
    let η := Units.map f.toMonoidHom ζ
    (t : S) * (partitionResidueCount stat t r : S) =
      ∑ j ∈ range t, (↑(η ^ (-(r.val : ℤ) * j)) : S) *
        ∑ p : n.Partition, (↑((η ^ j) ^ stat p) : S) := by
  intro η
  by_cases ht : t = 0
  · subst t
    simp
  have : NeZero t := ⟨ht⟩
  classical
  calc
    _ = ∑ p : n.Partition, if (stat p : ZMod t) = r then (t : S) else 0 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, partitionResidueCount_def]
      exact Nat.cast_commute _ _
    _ = ∑ p : n.Partition, ∑ j ∈ range t,
        (↑(η ^ ((stat p - r.val) * (j : ℤ))) : S) := by
      refine sum_congr rfl fun p _ ↦ ?_
      simpa only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, sub_eq_zero] using
        (sum_zpow_character_map_eq_indicator f ζ hζ (stat p - r.val)).symm
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun p _ ↦ ?_
      rw [← zpow_natCast η j, ← zpow_mul, ← Units.val_mul, ← zpow_add]
      exact congrArg (fun k : ℤ ↦ (↑(η ^ k) : S)) (by ring)

private theorem partitionResidueGenFun_characterFilter_aux {R S : Type*} [CommRing R]
    [NoZeroDivisors R] [CommSemiring S] (f : R →+* S) {t : ℕ} (ζ : Rˣ)
    (hζ : IsPrimitiveRoot (ζ : R) t) (stat : ∀ n : ℕ, n.Partition → ℤ) (r : ZMod t)
    (F : PowerSeries S[T;T⁻¹]) (hF : ∀ n, coeff n F = ∑ p : n.Partition, T (stat n p)) :
    let η := Units.map f.toMonoidHom ζ
    PowerSeries.C (t : S) * partitionResidueGenFun S stat t r =
      ∑ j ∈ range t, PowerSeries.C (↑(η ^ (-(r.val : ℤ) * j)) : S) *
        map (LaurentPolynomial.eval₂ (RingHom.id S) (η ^ j)) F := by
  intro η
  apply PowerSeries.ext
  intro n
  rw [coeff_C_mul, coeff_partitionResidueGenFun, map_sum]
  simp_rw [coeff_C_mul, coeff_map, hF, map_sum, LaurentPolynomial.eval₂_T]
  exact partitionResidueCount_characterFilter f ζ hζ (stat n) r

/-- The multiplied formal character filter for the rank generating series, with scalar change. -/
theorem rankGenFun_characterFilter {R S : Type*} [CommRing R] [NoZeroDivisors R] [CommSemiring S]
    (f : R →+* S) {t : ℕ} (ζ : Rˣ) (hζ : IsPrimitiveRoot (ζ : R) t) (r : ZMod t) :
    let η := Units.map f.toMonoidHom ζ
    PowerSeries.C (t : S) * partitionResidueGenFun S (fun _ ↦ rank) t r =
      ∑ j ∈ range t, PowerSeries.C (↑(η ^ (-(r.val : ℤ) * j)) : S) *
        map (LaurentPolynomial.eval₂ (RingHom.id S) (η ^ j)) (rankGenFun S) :=
  partitionResidueGenFun_characterFilter_aux f ζ hζ (fun _ ↦ rank) r _ coeff_rankGenFun

/-- The multiplied formal character filter for the crank generating series, with scalar change. -/
theorem crankGenFun_characterFilter {R S : Type*} [CommRing R] [NoZeroDivisors R] [CommSemiring S]
    (f : R →+* S) {t : ℕ} (ζ : Rˣ) (hζ : IsPrimitiveRoot (ζ : R) t) (r : ZMod t) :
    let η := Units.map f.toMonoidHom ζ
    PowerSeries.C (t : S) * partitionResidueGenFun S (fun _ ↦ crank) t r =
      ∑ j ∈ range t, PowerSeries.C (↑(η ^ (-(r.val : ℤ) * j)) : S) *
        map (LaurentPolynomial.eval₂ (RingHom.id S) (η ^ j)) (crankGenFun S) :=
  partitionResidueGenFun_characterFilter_aux f ζ hζ (fun _ ↦ crank) r _ coeff_crankGenFun

end Nat.Partition
