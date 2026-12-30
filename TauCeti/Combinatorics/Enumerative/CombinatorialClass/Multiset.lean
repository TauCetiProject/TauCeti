/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.GenFun
public import Mathlib.RingTheory.PowerSeries.Exp
public import TauCeti.Combinatorics.Enumerative.CombinatorialClass.Basic
public import TauCeti.RingTheory.PowerSeries.DilationSum
import TauCeti.Combinatorics.Enumerative.Partition.GenFunTerm
import TauCeti.Data.Finset.Finsupp
import TauCeti.Data.Finsupp.Weight
import TauCeti.RingTheory.PowerSeries.ColoredEuler
import TauCeti.RingTheory.PowerSeries.EulerTransform
import TauCeti.RingTheory.PowerSeries.Log.Basic

/-!
# The multiset construction on combinatorial classes

The class `MSET(A)` of a combinatorial class `A` consists of the finite multisets of objects of
`A`, the size of a multiset being the sum of the sizes of its elements, with multiplicity. If `A`
has finite sizes and no object of size `0`, then `MSET(A)` has finite sizes, and its ordinary
generating function has two closed forms (Flajolet–Sedgewick, Theorem I.1):

* the *product form* `MSET(A)(x) = ∏_{n ≥ 1} (1 - xⁿ)^{-Aₙ}`, the product converging
  coefficientwise, where `Aₙ` is the number of objects of size `n` and the factor
  `(1 - xⁿ)^{-c}` is written by its coefficients `∑_j (c multichoose j) x^{nj}`, so that the
  statement holds over every commutative semiring;
* the *exponential form* `MSET(A)(x) = exp (∑_{k ≥ 1} A(xᵏ)/k)` over a commutative `ℚ`-algebra,
  with Pólya's exponent `PowerSeries.polyaExponent`.

Without the hypothesis on size `0` both fail: one object of size `0` already gives infinitely many
multisets of size `0`. The product form is the one the series of unlabelled rooted trees satisfies
(Pólya's equation), the trees being the multisets of their subtrees below the root.

## Main definitions

* `TauCeti.CombinatorialClass.mset`: the class `MSET(A)` of finite multisets of objects.

## Main results

* `TauCeti.CombinatorialClass.FiniteSizes.mset`: `MSET(A)` has finite sizes when `A` has finite
  sizes and no object of size `0`.
* `TauCeti.CombinatorialClass.count_mset_eq_zero_of_size_eq_zero`: if `A` has an object of size
  `0`, then every count of `MSET(A)` is `0`.
* `TauCeti.CombinatorialClass.count_mset`: the number of multisets of size `n` as a sum over the
  partitions of `n`.
* `TauCeti.CombinatorialClass.hasProd_ogf_mset`: the product form
  `MSET(A)(x) = ∏_{n ≥ 1} (1 - xⁿ)^{-Aₙ}`.
* `TauCeti.CombinatorialClass.ogf_mset`: the exponential form
  `MSET(A)(x) = exp (∑_{k ≥ 1} A(xᵏ)/k)`.

## Implementation notes

The proof identifies a multiset with its multiplicity function `A.Carrier →₀ ℕ`, so that
`MSET(A)` of size `n` is counted by the multiplicity functions of total weight `n`. Over `ℤ`,
`PowerSeries.hasProd_expand_invOneSubPow_zpow_natCard_fiber` writes their series as the Euler
product with exponents `Aₙ`, and `PowerSeries.subst_exp_eq_map_of_hasProd` takes the product to
the exponential form. The same Euler product is the image of the colored-partition series
`TauCeti.coloredEulerSeries`, which gives the counts; the product form over a commutative semiring
is then Mathlib's `Nat.Partition.hasProd_genFun`.

## References

* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Theorem I.1, p. 27.

The statements follow `hasProd_ogf_mset` and `ogf_mset_eq_exp` of B. Braams, `lean-COMB`,
`COMB/GeneratingFunctions/Unlabelled.lean` (<https://github.com/bjbraams/lean-COMB>).
-/

public section

open Finset PowerSeries
open scoped PowerSeries.WithPiTopology

universe u

namespace TauCeti

namespace CombinatorialClass

variable (A : CombinatorialClass.{u})

/-- The class `MSET(A)` of **finite multisets** of objects of `A`; the size of a multiset is the sum
of the sizes of its elements, counted with multiplicity. -/
@[expose] def mset : CombinatorialClass.{u} :=
  ⟨Multiset A.Carrier, fun s => (s.map A.size).sum⟩

/-- The size of a multiset is the sum of the sizes of its elements. -/
@[simp]
theorem size_mset (s : Multiset A.Carrier) : A.mset.size s = (s.map A.size).sum :=
  rfl

variable {A}

/-! ### Multisets as multiplicity functions -/

/-- The size of an object of a class with no object of size `0`, as a positive integer. -/
private def psize (hpos : ∀ a, A.size a ≠ 0) (a : A.Carrier) : ℕ+ :=
  ⟨A.size a, Nat.pos_of_ne_zero (hpos a)⟩

@[simp]
private theorem coe_psize (hpos : ∀ a, A.size a ≠ 0) (a : A.Carrier) :
    (psize hpos a : ℕ) = A.size a :=
  rfl

/-- The multisets of size `n` correspond, through their multiplicity functions, to the weighted
antidiagonal of the sizes. -/
private noncomputable def msetSizeEquiv (hA : A.FiniteSizes) (hpos : ∀ a, A.size a ≠ 0) (n : ℕ) :
    {s : A.mset.Carrier // A.mset.size s = n} ≃
      (hA.finite_setOf_size_le n).toFinset.weightedFinsuppAntidiag (psize hpos) n := by
  classical
  refine Multiset.toFinsupp.toEquiv.subtypeEquiv fun s => ?_
  rw [AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv,
    Finset.mem_weightedFinsuppAntidiag_iff_weight_eq fun c hc => by simpa using hc,
    Finsupp.weight_toFinsupp, size_mset]
  simp only [coe_psize]

/-- `MSET(A)` has finite sizes when `A` has finite sizes and no object of size `0`. -/
theorem FiniteSizes.mset (hA : A.FiniteSizes) (h0 : A.count 0 = 0) : A.mset.FiniteSizes :=
  (finiteSizes_iff _).2 fun n => Finite.of_equiv _ (msetSizeEquiv hA (hA.size_ne_zero h0) n).symm

/-- If `A` has an object of size `0`, then every count of `MSET(A)` is `0`: a size occurring in
`MSET(A)` occurs infinitely often. -/
theorem count_mset_eq_zero_of_size_eq_zero {a : A.Carrier} (ha : A.size a = 0) (n : ℕ) :
    A.mset.count n = 0 := by
  rw [count_def, Nat.card_eq_zero, ← not_nonempty_iff, ← imp_iff_not_or]
  rintro ⟨(s : Multiset A.Carrier), hs⟩
  refine .of_injective (fun k : ℕ => (⟨s + Multiset.replicate k a, ?_⟩ :
    {s : A.mset.Carrier // A.mset.size s = n})) fun k l hkl => ?_
  · simpa [ha] using hs
  · simpa using congrArg (fun t => Multiset.card t.val) hkl

/-- The objects of positive size `r` are the fibre of `psize` over `r`. -/
private theorem natCard_preimage_psize (hpos : ∀ a, A.size a ≠ 0) (r : ℕ+) :
    Nat.card (psize hpos ⁻¹' {r}) = A.count r := by
  rw [count_def]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun c => by
    rw [Set.mem_preimage, Set.mem_singleton_iff, ← PNat.coe_inj, coe_psize])

/-! ### The product form -/

/-- **The Euler product over `ℤ`**: `MSET(A)(x) = ∏_{r ≥ 1} (1 - xʳ)^{-Aᵣ}`, with the factors
written as expansions of powers of the unit `(1 - x)⁻¹`. -/
private theorem hasProd_ogf_mset_int (hA : A.FiniteSizes) (h0 : A.count 0 = 0) :
    HasProd (fun r : ℕ+ ↦ expand r r.ne_zero (↑(invOneSubPow ℤ 1 ^ (A.count r : ℤ)) : ℤ⟦X⟧))
      (A.mset.ogf ℤ) := by
  have hpos := hA.size_ne_zero h0
  have hm (n : ℕ) : {c | (psize hpos c : ℕ) ≤ n}.Finite := hA.finite_setOf_size_le n
  have h := hasProd_expand_invOneSubPow_zpow_natCard_fiber (R := ℤ) hm
  have hT : (PowerSeries.mk fun n ↦
      (#((hm n).toFinset.weightedFinsuppAntidiag (psize hpos) n) : ℤ)) = A.mset.ogf ℤ := by
    ext n
    rw [coeff_mk, coeff_ogf, count_def, Nat.card_congr (msetSizeEquiv hA hpos n),
      Nat.card_eq_finsetCard]
    -- the two finite sets of indices agree, `psize hpos c` having value `A.size c`
    rfl
  rw [hT] at h
  exact h.congr_fun fun r => by rw [natCard_preimage_psize]

/-- **Counting multisets**: if `A` has finite sizes and no object of size `0`, the number of
multisets of size `n` is the sum over the partitions `p` of `n` of the products
`∏_i (Aᵢ multichoose (multiplicity of i in p))`. -/
theorem count_mset (hA : A.FiniteSizes) (h0 : A.count 0 = 0) (n : ℕ) :
    A.mset.count n =
      ∑ p : n.Partition, p.parts.toFinsupp.prod fun i c ↦ (A.count i).multichoose c := by
  -- Over `ℤ`, both series are the Euler product with exponents `Aᵣ`.
  have h := congrArg (coeff n)
    ((hasProd_map_coloredEulerSeries A.count).unique (hasProd_ogf_mset_int hA h0))
  rw [coeff_map, coeff_ogf, coeff_coloredEulerSeries, Nat.coe_castRingHom] at h
  exact_mod_cast h.symm

/-- **The multiset construction, product form** (Flajolet–Sedgewick, Theorem I.1): if `A` has
finite sizes and no object of size `0`, then `MSET(A)` has finite sizes and
`MSET(A)(x) = ∏_{n ≥ 1} (1 - xⁿ)^{-Aₙ}`, the product converging coefficientwise. The factor
`(1 - xⁿ)^{-c} = ∑_j (c multichoose j) x^{nj}` is written by its coefficients, so that the
statement holds over every commutative semiring. -/
theorem hasProd_ogf_mset (R : Type*) [CommSemiring R] [TopologicalSpace R] (hA : A.FiniteSizes)
    (h0 : A.count 0 = 0) :
    A.mset.FiniteSizes ∧
      HasProd (fun n : ℕ => PowerSeries.mk fun m =>
          if (n + 1) ∣ m then ((A.count (n + 1)).multichoose (m / (n + 1)) : R) else 0)
        (A.mset.ogf R) := by
  refine ⟨hA.mset h0, ?_⟩
  have hgen : Nat.Partition.genFun (fun j k ↦ ((A.count j).multichoose k : R)) = A.mset.ogf R := by
    ext n
    rw [Nat.Partition.coeff_genFun, coeff_ogf, count_mset hA h0 n, Nat.cast_sum]
    exact sum_congr rfl fun p _ => (Nat.cast_finsuppProd _ _).symm
  have h := Nat.Partition.hasProd_genFun (fun j k ↦ ((A.count j).multichoose k : R))
  rw [hgen] at h
  exact h.congr_fun fun i =>
    (Nat.Partition.one_add_genFunTerm (fun j k ↦ ((A.count j).multichoose k : R)) (by simp)).symm

/-! ### The exponential form -/

/-- **The multiset construction, exponential form** (Flajolet–Sedgewick, Theorem I.1): over a
commutative `ℚ`-algebra, if `A` has finite sizes and no object of size `0`, then
`MSET(A)(x) = exp (∑_{k ≥ 1} A(xᵏ)/k)`. -/
theorem ogf_mset (R : Type*) [CommRing R] [Algebra ℚ R] (hA : A.FiniteSizes)
    (h0 : A.count 0 = 0) :
    A.mset.ogf R = (exp R).subst (polyaExponent (A.ogf R)) := by
  have hP : (PowerSeries.mk fun n : ℕ ↦ (n : ℚ)⁻¹ •
      ((∑ d ∈ n.divisors, (d : ℤ) * A.count d : ℤ) : ℚ)) = polyaExponent (A.ogf ℚ) := by
    ext n
    rw [coeff_mk, coeff_polyaExponent_eq_inv_smul_sum_divisors]
    simp [coeff_ogf]
  have hQ : (exp ℚ).subst (polyaExponent (A.ogf ℚ)) = A.mset.ogf ℚ := by
    rw [← hP, subst_exp_eq_map_of_hasProd (e := fun r ↦ (A.count r : ℤ))
      (hasProd_ogf_mset_int hA h0) fun _ _ => rfl, map_ogf]
  rw [← map_ogf A.mset (algebraMap ℚ R), ← hQ,
    map_subst_exp _ (HasSubst.of_constantCoeff_zero' (constantCoeff_polyaExponent _)),
    map_polyaExponent, map_ogf]

end CombinatorialClass

end TauCeti
