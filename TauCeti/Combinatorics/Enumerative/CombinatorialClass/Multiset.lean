/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.RingTheory.PowerSeries.Substitution
public import TauCeti.Combinatorics.Enumerative.CombinatorialClass.Basic
public import TauCeti.RingTheory.PowerSeries.DilationSum
import TauCeti.Data.Finset.Finsupp
import TauCeti.Data.Finsupp.Weight
import TauCeti.RingTheory.PowerSeries.ColoredEuler

/-!
# The multiset construction

The multiset construction `MSET(A)` of a combinatorial class `A` is the class of finite
multisets of objects of `A`, the size of a multiset being the sum of the sizes of its elements.
If `A` has finite sizes and no object of size `0`, then `MSET(A)` has finite sizes and its
ordinary generating function is given by Pólya's formulas (Flajolet–Sedgewick, Theorem I.1):

* the product form `MSET(A)(x) = ∏_{n ≥ 1} (1 - xⁿ)^{-Aₙ}`, the product converging
  coefficientwise, with the factor `(1 - xⁿ)^{-c}` written by its coefficients as
  `∑_j multichoose(c, j) x^{nj}`, over every commutative semiring with a topology;
* the exponential form `MSET(A)(x) = exp (∑_{k ≥ 1} A(xᵏ)/k)`, over every commutative
  `ℚ`-algebra, with Pólya's exponent `PowerSeries.polyaExponent`.

A multiset of objects of size at most `d` is its multiplicity function, so the multisets of
total size `d` are the points of a weighted antidiagonal (`Finset.weightedFinsuppAntidiag`), which
`PowerSeries.hasProd_expand_invOneSubPow_zpow_natCard_fiber` counts by grouping objects by size.
Uniqueness of this product over `ℤ` identifies the generating function over `ℕ` with
`TauCeti.coloredEulerSeries A.count`. Mapping coefficients then gives the partition product
`Nat.Partition.hasProd_genFun` over every commutative semiring. The Euler transform
`PowerSeries.subst_exp_eq_map_of_hasProd` takes the product form over `ℤ` to the exponential
form over `ℚ`. We then map this identity to every commutative `ℚ`-algebra.

## Main definitions

* `TauCeti.CombinatorialClass.mset`: the multiset construction `MSET(A)`.

## Main statements

* `TauCeti.CombinatorialClass.hasProd_ogf_mset`: the product form.
* `TauCeti.CombinatorialClass.ogf_mset`: the exponential form.

## References

* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Theorem I.1, p. 27.

The construction is adapted from B. Braams, `lean-COMB`, `COMB/GeneratingFunctions/Unlabelled.lean`
(<https://github.com/bjbraams/lean-COMB>).
-/

public section

open Finset PowerSeries
open scoped PowerSeries.WithPiTopology

universe u

namespace TauCeti

namespace CombinatorialClass

variable (A : CombinatorialClass.{u})

/-- The **multiset construction** `MSET(A)`: finite multisets of objects; the size of a multiset
is the sum of the sizes of its elements. -/
@[expose] def mset : CombinatorialClass.{u} :=
  ⟨Multiset A.Carrier, fun s => (s.map A.size).sum⟩

/-- The size of a multiset is the sum of the sizes of its elements. -/
@[simp]
theorem size_mset (s : Multiset A.Carrier) : A.mset.size s = (s.map A.size).sum :=
  rfl

variable {A}

/-- The size of an object of a class with finite sizes and no object of size `0`, as a positive
integer. -/
private def sizePNat (hA : A.FiniteSizes) (h0 : A.count 0 = 0) (a : A.Carrier) : ℕ+ :=
  ⟨A.size a, Nat.pos_of_ne_zero (hA.size_ne_zero h0 a)⟩

/-- The multisets of total size `d` of objects of a class without objects of size `0` are their
multiplicity functions: the points of the weighted antidiagonal over the objects of size at most
`d`. -/
private noncomputable def msetSizeEquiv (hA : A.FiniteSizes) (h0 : A.count 0 = 0) (d : ℕ) :
    {M : A.mset.Carrier // A.mset.size M = d} ≃
      ((hA.finite_setOf_size_le d).toFinset.weightedFinsuppAntidiag (sizePNat hA h0) d) := by
  classical
  refine Multiset.toFinsupp.toEquiv.subtypeEquiv fun M => ?_
  rw [Finset.mem_weightedFinsuppAntidiag_iff_weight_eq (m := sizePNat hA h0)
    fun a ha => (hA.finite_setOf_size_le d).mem_toFinset.2 ha, size_mset]
  exact (Finsupp.weight_toFinsupp A.size M).congr_left.symm

/-- The Euler product over `ℤ`, grouped by the positive sizes of the objects. -/
private theorem hasProd_mset_int (hA : A.FiniteSizes) (h0 : A.count 0 = 0) :
    HasProd (fun r : ℕ+ =>
      expand r r.ne_zero (↑(invOneSubPow ℤ 1 ^ (A.count r : ℤ)) : ℤ⟦X⟧)) (A.mset.ogf ℤ) := by
  have hcount (r : ℕ+) : Nat.card (sizePNat hA h0 ⁻¹' {r}) = A.count r := by
    rw [count_def]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun a => ?_)
    exact PNat.coe_injective.eq_iff.symm
  have h := hasProd_expand_invOneSubPow_zpow_natCard_fiber (R := ℤ) (m := sizePNat hA h0)
    hA.finite_setOf_size_le
  simp_rw [hcount] at h
  convert h using 1
  ext d
  rw [coeff_ogf, coeff_mk, count_def, Nat.card_congr (msetSizeEquiv hA h0 d),
    Nat.card_eq_finsetCard]
  -- The two finite sets agree because the value of `sizePNat hA h0 a` is `A.size a`.
  rfl

/-- If `A` has finite sizes and no object of size `0`, then `MSET(A)` has finitely many objects of
each size. -/
theorem FiniteSizes.mset (hA : A.FiniteSizes) (h0 : A.count 0 = 0) : A.mset.FiniteSizes :=
  (finiteSizes_iff _).2 fun d => Finite.of_equiv _ (msetSizeEquiv hA h0 d).symm

/-- **The multiset construction, product form** (Flajolet–Sedgewick, Theorem I.1): if `A` has
finite sizes and no object of size `0`, then `MSET(A)` has finite sizes and
`MSET(A)(x) = ∏_{n ≥ 1} (1 - xⁿ)^{-Aₙ}`, the product converging coefficientwise, with the factor
`(1 - xⁿ)^{-c}` written as `∑_j multichoose(c, j) x^{nj}`. This holds over every commutative
semiring with a topology. -/
theorem hasProd_ogf_mset (R : Type*) [CommSemiring R] [TopologicalSpace R] (hA : A.FiniteSizes)
    (h0 : A.count 0 = 0) :
    A.mset.FiniteSizes ∧
      HasProd (fun n : ℕ => PowerSeries.mk fun m =>
          if (n + 1) ∣ m then (Nat.multichoose (A.count (n + 1)) (m / (n + 1)) : R) else 0)
        (A.mset.ogf R) := by
  refine ⟨hA.mset h0, ?_⟩
  have h : A.mset.ogf ℕ = coloredEulerSeries A.count := by
    apply PowerSeries.map_injective (Nat.castRingHom ℤ) (Nat.cast_injective (R := ℤ))
    rw [map_ogf]
    exact (hasProd_mset_int hA h0).unique (hasProd_map_coloredEulerSeries A.count)
  rw [← A.mset.map_ogf (Nat.castRingHom R), h, map_coloredEulerSeries]
  convert Nat.Partition.hasProd_genFun (fun m l => (Nat.multichoose (A.count m) l : R)) using 1
  funext n
  ext m
  by_cases hm : m = 0 <;> simp [Nat.Partition.genFunTerm, coeff_one, hm]

/-- **The multiset construction, exponential form** (Flajolet–Sedgewick, Theorem I.1): if `A` has
finite sizes and no object of size `0`, then `MSET(A)(x) = exp (∑_{k ≥ 1} A(xᵏ)/k)` over every
commutative `ℚ`-algebra. -/
theorem ogf_mset (R : Type*) [CommRing R] [Algebra ℚ R] (hA : A.FiniteSizes)
    (h0 : A.count 0 = 0) :
    A.mset.ogf R = (PowerSeries.exp R).subst (PowerSeries.polyaExponent (A.ogf R)) := by
  -- The Euler transform identifies the exponential over `ℚ`.
  have hQ := subst_exp_eq_map_of_hasProd (e := fun n => (A.count n : ℤ))
    (N := fun n => ∑ d ∈ n.divisors, (d : ℤ) * A.count d) (hasProd_mset_int hA h0) fun _ _ => rfl
  have hP : polyaExponent (A.ogf ℚ) = PowerSeries.mk fun n => (n : ℚ)⁻¹ •
      ((∑ d ∈ n.divisors, (d : ℤ) * A.count d : ℤ) : ℚ) := by
    ext n
    simp
  rw [← hP, map_ogf] at hQ
  -- Mathlib's `PowerSeries.map_subst` is stated with `MvPowerSeries.map`, which agrees with
  -- `PowerSeries.map` by definition.
  have hm : map (algebraMap ℚ R) ((exp ℚ).subst (polyaExponent (A.ogf ℚ))) =
      (map (algebraMap ℚ R) (exp ℚ)).subst (map (algebraMap ℚ R) (polyaExponent (A.ogf ℚ))) :=
    map_subst (hasSubst_polyaExponent _) _
  rw [← A.mset.map_ogf (algebraMap ℚ R), ← hQ, hm]
  simp

end CombinatorialClass

end TauCeti
