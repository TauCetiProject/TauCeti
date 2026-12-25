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
import TauCeti.RingTheory.PowerSeries.EulerTransform
import TauCeti.RingTheory.PowerSeries.InvOneSubPow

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
The factors of size above `d` do not change the coefficient of `x^d`
(`PowerSeries.coeff_prod_expand_of_subset`). The counting is done over `ℤ` and transferred
to every semiring through `ℕ`. The Euler transform
`PowerSeries.subst_exp_eq_map_of_hasProd` takes the product form over `ℤ` to the exponential
form over `ℚ`. We then map this identity to every commutative `ℚ`-algebra.

## Main definitions

* `TauCeti.CombinatorialClass.mset`: the multiset construction `MSET(A)`.

## Main statements

* `TauCeti.CombinatorialClass.count_mset`: the number of multisets of size `d` as a coefficient of
  a finite product.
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
  set T := (hA.finite_setOf_size_le d).toFinset
  -- A multiset with elements in `T` has size `∑_{a ∈ T} |a| · mult(a)`.
  have hsum (hM : M.toFinset ⊆ T) :
      A.mset.size M = ∑ a ∈ T, A.size a * (Multiset.toFinsupp M a : ℕ) := by
    rw [size_mset, Finset.sum_multiset_map_count, sum_subset hM fun a _ ha => ?_]
    · exact sum_congr rfl fun a _ => by rw [Multiset.toFinsupp_apply, smul_eq_mul, mul_comm]
    · rw [Multiset.mem_toFinset, ← Multiset.count_eq_zero] at ha
      rw [ha, zero_smul]
  simp only [AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe]
  rw [mem_weightedFinsuppAntidiag, Multiset.toFinsupp_support]
  simp only [sizePNat, PNat.mk_coe]
  refine ⟨fun hM => ?_, fun ⟨hT, hM⟩ => (hsum hT).trans hM⟩
  have hT : M.toFinset ⊆ T := fun a ha => by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ← hM]
    exact Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ (Multiset.mem_toFinset.1 ha))
  exact ⟨hT, (hsum hT).symm.trans hM⟩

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

/-- For a class with finite sizes and no object of size `0`, the coefficient of `x^d` in
`∏_{n ∈ s} (1 - x^(n + 1))^{-A (n + 1)}`, over `ℤ`, is the number of multisets of total size `d` as
soon as `s` contains every `n < d`. -/
private theorem coeff_prod_expand_eq_count_mset (hA : A.FiniteSizes) (h0 : A.count 0 = 0) {d : ℕ}
    {s : Finset ℕ} (hs : range d ⊆ s) :
    coeff d (∏ n ∈ s,
      expand (n + 1) n.succ_ne_zero (invOneSubPow ℤ (A.count (n + 1)) : ℤ⟦X⟧)) =
        A.mset.count d := by
  have h := (hasProd_expand_invOneSubPow_zpow_iff (e := fun n => (A.count n : ℤ))).mp
    (hasProd_mset_int hA h0) d
  have hd := X_pow_dvd_iff.mp h d (Nat.lt_succ_self d)
  simp only [map_sub, coeff_ogf, zpow_natCast, invOneSubPow_one_pow, sub_eq_zero] at hd
  rw [hd]
  -- The factor of index `n` is expanded by `n + 1 = n.succPNat`.
  exact coeff_prod_expand_of_subset (m := Nat.succPNat)
    (f := fun n => (invOneSubPow ℤ (A.count (n + 1)) : ℤ⟦X⟧)) hs
    (fun n _ hn => by simpa using hn) fun n _ _ => by simp [← mk_multichoose_eq_invOneSubPow]

/-- **The number of multisets of a given size** (Flajolet–Sedgewick, Theorem I.1): if `A` has
finite sizes and no object of size `0`, the number of multisets of total size `d` is the
coefficient of `x^d` in `∏_{n ∈ s} (1 - x^(n + 1))^{-A (n + 1)}`, for every finite set `s`
containing all `n < d`. The factor `(1 - x^(n + 1))^{-c}` is written as
`∑_j multichoose(c, j) x^((n + 1) j)`, so that this holds over every commutative semiring. -/
theorem count_mset (R : Type*) [CommSemiring R] (hA : A.FiniteSizes) (h0 : A.count 0 = 0)
    {d : ℕ} {s : Finset ℕ} (hs : range d ⊆ s) :
    (A.mset.count d : R) = coeff d (∏ n ∈ s, PowerSeries.mk fun m =>
      if (n + 1) ∣ m then (Nat.multichoose (A.count (n + 1)) (m / (n + 1)) : R) else 0) := by
  rw [← natCast_coeff_prod_mk_multichoose R s (fun n => n + 1) (fun n => A.count (n + 1))]
  -- The count over `ℕ` is the count over `ℤ`, where the factors are `(1 - x^(n + 1))^{-A (n + 1)}`.
  congr 1
  refine Nat.cast_injective (R := ℤ) ?_
  rw [natCast_coeff_prod_mk_multichoose, ← coeff_prod_expand_eq_count_mset hA h0 hs]
  simp only [expand_invOneSubPow_eq_mk]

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
  rw [HasProd, WithPiTopology.tendsto_iff_coeff_tendsto]
  refine fun d => tendsto_atTop_of_eventually_const (i₀ := range d) fun s hs => ?_
  rw [coeff_ogf, count_mset R hA h0 hs]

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
