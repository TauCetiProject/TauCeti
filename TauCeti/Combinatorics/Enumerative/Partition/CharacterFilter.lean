/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.Combinatorics.Enumerative.Partition.RankCrank
public import TauCeti.Combinatorics.Enumerative.Partition.ResidueCount

import TauCeti.RingTheory.RootsOfUnity.Orthogonality
import TauCeti.RingTheory.RootsOfUnity.PrimeOrder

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

Conversely, for a prime modulus `p` and coefficients in a domain of characteristic zero, the
vanishing of the character sum `∑_r N(r) ζ ^ r` at a primitive `p`-th root of unity forces all
the residue counts `N(r)` to be equal, since the only integral relation among the powers of `ζ` is
the vanishing of their sum
(`Nat.Partition.residueCount_eq_of_sum_residueCount_mul_pow_eq_zero`).
-/

public section

open Finset PowerSeries LaurentPolynomial

namespace Nat.Partition

/-- At a unit of period `t`, signed Laurent weights can be grouped into their residue counts. -/
theorem sum_residueCount_mul_pow_eq_sum_zpow {S : Type*} [Semiring S] {n t : ℕ}
    [NeZero t] (ζ : Sˣ) (hζ : ζ ^ t = 1) (stat : n.Partition → ℤ) :
    (∑ r : ZMod t, (residueCount stat t r : S) * (ζ : S) ^ r.val) =
      ∑ p : n.Partition, (↑(ζ ^ stat p) : S) := by
  rw [← sum_fiberwise univ (fun p ↦ (stat p : ZMod t))]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [residueCount_def, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [zpow_eq_zpow_emod' (stat p) hζ, ← ZMod.val_intCast, zpow_natCast,
    Units.val_pow_eq_pow_val, (mem_filter.1 hp).2]

/-- If a Laurent coefficient sums the monomials of a partition statistic, evaluating at a unit of
period `t` groups those monomials by the statistic's residues modulo `t`. -/
theorem coeff_map_eval₂_eq_sum_residueCount {S : Type*} [CommSemiring S]
    {n t : ℕ} [NeZero t] (ζ : Sˣ) (hζ : ζ ^ t = 1) (stat : n.Partition → ℤ)
    (F : PowerSeries S[T;T⁻¹]) (hF : coeff n F = ∑ p : n.Partition, T (stat p)) :
    coeff n (map (LaurentPolynomial.eval₂ (RingHom.id S) ζ) F) =
      ∑ r : ZMod t, (residueCount stat t r : S) * (ζ : S) ^ r.val := by
  rw [coeff_map, hF, map_sum]
  simp_rw [LaurentPolynomial.eval₂_T]
  exact (sum_residueCount_mul_pow_eq_sum_zpow ζ hζ stat).symm

/-- A rank coefficient evaluated at a root of unity only depends on the rank residue counts. -/
theorem coeff_map_eval₂_rankGenFun_eq_sum_residueCount {S : Type*} [CommSemiring S]
    {t : ℕ} [NeZero t] (ζ : Sˣ) (hζ : ζ ^ t = 1) (n : ℕ) :
    coeff n (map (LaurentPolynomial.eval₂ (RingHom.id S) ζ) (rankGenFun S)) =
      ∑ r : ZMod t, (residueCount (rank (n := n)) t r : S) * (ζ : S) ^ r.val :=
  coeff_map_eval₂_eq_sum_residueCount ζ hζ rank _ (coeff_rankGenFun n)

/-- A crank coefficient evaluated at a root of unity only depends on the crank residue counts. -/
theorem coeff_map_eval₂_crankGenFun_eq_sum_residueCount {S : Type*} [CommSemiring S]
    {t : ℕ} [NeZero t] (ζ : Sˣ) (hζ : ζ ^ t = 1) (n : ℕ) :
    coeff n (map (LaurentPolynomial.eval₂ (RingHom.id S) ζ) (crankGenFun S)) =
      ∑ r : ZMod t, (residueCount (crank (n := n)) t r : S) * (ζ : S) ^ r.val :=
  coeff_map_eval₂_eq_sum_residueCount ζ hζ crank _ (coeff_crankGenFun n)

/-- The finite character filter, multiplied by the modulus, for a partition statistic. The root
of unity may be mapped to any target semiring, where it need no longer be primitive. -/
theorem residueCount_characterFilter {R S : Type*} [CommSemiring R] [IsCancelMulZero R]
    [Semiring S] (f : R →+* S) {n t : ℕ} (ζ : Rˣ)
    (hζ : IsPrimitiveRoot (ζ : R) t) (stat : n.Partition → ℤ) (r : ZMod t) :
    (t : S) * (residueCount stat t r : S) =
      ∑ j ∈ range t, (↑((Units.map f.toMonoidHom ζ) ^ (-(r.val : ℤ) * j)) : S) *
        ∑ p : n.Partition, (↑(((Units.map f.toMonoidHom ζ) ^ j) ^ stat p) : S) := by
  set η := Units.map f.toMonoidHom ζ
  by_cases ht : t = 0
  · subst t
    simp
  have : NeZero t := ⟨ht⟩
  classical
  calc
    _ = ∑ p : n.Partition, if (stat p : ZMod t) = r then (t : S) else 0 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, residueCount_def]
      exact Nat.cast_commute _ _
    _ = ∑ p : n.Partition, ∑ j ∈ range t,
        (↑(η ^ ((stat p - r.val) * (j : ℤ))) : S) := by
      refine sum_congr rfl fun p _ ↦ ?_
      simpa only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, sub_eq_zero] using
        (hζ.sum_map_units_zpow_mul_eq f (stat p - r.val)).symm
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun p _ ↦ ?_
      rw [← zpow_natCast η j, ← zpow_mul, ← Units.val_mul, ← zpow_add]
      exact congrArg (fun k : ℤ ↦ (↑(η ^ k) : S)) (by ring)

/-- The multiplied formal character filter for a Laurent series whose coefficients sum the
monomials of a partition statistic, evaluated at powers of a primitive root after scalar change. -/
theorem residueGenFun_characterFilter {R S : Type*} [CommSemiring R]
    [IsCancelMulZero R] [CommSemiring S] (f : R →+* S) {t : ℕ} (ζ : Rˣ)
    (hζ : IsPrimitiveRoot (ζ : R) t) (stat : ∀ n : ℕ, n.Partition → ℤ) (r : ZMod t)
    (F : PowerSeries S[T;T⁻¹]) (hF : ∀ n, coeff n F = ∑ p : n.Partition, T (stat n p)) :
    PowerSeries.C (t : S) * residueGenFun S stat t r =
      ∑ j ∈ range t, PowerSeries.C (↑((Units.map f.toMonoidHom ζ) ^ (-(r.val : ℤ) * j)) : S) *
        map (LaurentPolynomial.eval₂ (RingHom.id S) ((Units.map f.toMonoidHom ζ) ^ j)) F := by
  apply PowerSeries.ext
  intro n
  rw [coeff_C_mul, coeff_residueGenFun, map_sum]
  simp_rw [coeff_C_mul, coeff_map, hF, map_sum, LaurentPolynomial.eval₂_T]
  exact residueCount_characterFilter f ζ hζ (stat n) r

/-- The multiplied formal character filter for the rank generating series, with scalar change. -/
theorem rankGenFun_characterFilter {R S : Type*} [CommSemiring R] [IsCancelMulZero R]
    [CommSemiring S] (f : R →+* S) {t : ℕ} (ζ : Rˣ)
    (hζ : IsPrimitiveRoot (ζ : R) t) (r : ZMod t) :
    PowerSeries.C (t : S) * residueGenFun S (fun _ ↦ rank) t r =
      ∑ j ∈ range t, PowerSeries.C (↑((Units.map f.toMonoidHom ζ) ^ (-(r.val : ℤ) * j)) : S) *
        map (LaurentPolynomial.eval₂ (RingHom.id S) ((Units.map f.toMonoidHom ζ) ^ j))
          (rankGenFun S) :=
  residueGenFun_characterFilter f ζ hζ (fun _ ↦ rank) r _ coeff_rankGenFun

/-- The multiplied formal character filter for the crank generating series, with scalar change. -/
theorem crankGenFun_characterFilter {R S : Type*} [CommSemiring R] [IsCancelMulZero R]
    [CommSemiring S] (f : R →+* S) {t : ℕ} (ζ : Rˣ)
    (hζ : IsPrimitiveRoot (ζ : R) t) (r : ZMod t) :
    PowerSeries.C (t : S) * residueGenFun S (fun _ ↦ crank) t r =
      ∑ j ∈ range t, PowerSeries.C (↑((Units.map f.toMonoidHom ζ) ^ (-(r.val : ℤ) * j)) : S) *
        map (LaurentPolynomial.eval₂ (RingHom.id S) ((Units.map f.toMonoidHom ζ) ^ j))
          (crankGenFun S) :=
  residueGenFun_characterFilter f ζ hζ (fun _ ↦ crank) r _ coeff_crankGenFun

/-- **Equidistribution from a vanishing character sum.** In a domain of characteristic zero, the
residue counts modulo a prime `p` of a partition statistic are all equal as soon as their
character sum `∑_r N(r) ζ ^ r` at a primitive `p`-th root of unity `ζ` vanishes. -/
theorem residueCount_eq_of_sum_residueCount_mul_pow_eq_zero {K : Type*} [CommRing K]
    [IsDomain K] [CharZero K] {p n : ℕ} [hp : Fact p.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    (stat : n.Partition → ℤ)
    (h : ∑ r : ZMod p, (residueCount stat p r : K) * ζ ^ r.val = 0) (r s : ZMod p) :
    residueCount stat p r = residueCount stat p s := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  set c : ℕ → ℤ := fun i ↦ residueCount stat p (i : ZMod p)
  have hc : ∑ i ∈ range p, (c i : K) * ζ ^ i = 0 := by
    rw [← h]
    refine sum_nbij' (fun i ↦ (i : ZMod p)) ZMod.val (by simp) (by simp [ZMod.val_lt])
      (fun i hi ↦ ZMod.val_cast_of_lt (mem_range.1 hi)) (by simp) fun i hi ↦ ?_
    simp [c, ZMod.val_cast_of_lt (mem_range.1 hi)]
  have hall := (hζ.sum_intCast_mul_pow_eq_zero_iff c).1 hc
  have key (t : ZMod p) : residueCount stat p t = residueCount stat p 0 := by
    have := hall t.val (ZMod.val_lt t)
    simpa [c] using this
  rw [key r, key s]

end Nat.Partition
