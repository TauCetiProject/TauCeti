/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.CombinatorialClass.Multiset
import TauCeti.Combinatorics.Enumerative.CombinatorialClass.HasSum
import TauCeti.Combinatorics.Enumerative.Partition.GenFunTerm
import TauCeti.RingTheory.PowerSeries.EulerTransform
import TauCeti.RingTheory.PowerSeries.Exp.Subst
import TauCeti.Topology.Algebra.InfiniteSum.Sigma

/-!
# The powerset construction on combinatorial classes

The class `PSET(A)` of a combinatorial class `A` consists of the finite sets of objects of `A`, the
size of a set being the sum of the sizes of its elements. If `A` has finite sizes, then so does
`PSET(A)`, even when `A` has objects of size `0`, and
`PSET(A)(x) = ∏_{n ≥ 0} (1 + xⁿ)^{Aₙ}`, where `Aₙ` is the number of objects of size `n`. If moreover
`A` has no object of size `0`, the ordinary generating function of `PSET(A)` has the two closed
forms of Flajolet–Sedgewick, Theorem I.1:

* the *product form* `PSET(A)(x) = ∏_{n ≥ 1} (1 + xⁿ)^{Aₙ}` over every commutative semiring, the
  product converging coefficientwise;
* the *exponential form* `PSET(A)(x) = exp (∑_{k ≥ 1} (-1)^{k-1} A(xᵏ)/k)` over a commutative
  `ℚ`-algebra, with the signed exponent `PowerSeries.signedPolyaExponent`.

An object of size `0` contributes the factor `2` to `PSET(A)(x)`, which neither closed form has.

The two constructions `PSET` and `MSET` are related by *Vallée's identity*
`PSET(A)(x) · MSET(A)(x²) = MSET(A)(x)`: a multiset is a set, the objects of odd multiplicity,
together with twice a multiset. The exponential form of `PSET(A)` is deduced from that of `MSET(A)`
through this identity.

## Main definitions

* `TauCeti.CombinatorialClass.pset`: the class `PSET(A)` of finite sets of objects.

## Main results

* `TauCeti.CombinatorialClass.FiniteSizes.pset`: `PSET(A)` has finite sizes when `A` does.
* `TauCeti.CombinatorialClass.hasProd_one_add_X_pow_pow_count`: the product
  `PSET(A)(x) = ∏_{n ≥ 0} (1 + xⁿ)^{Aₙ}`, with objects of size `0` allowed.
* `TauCeti.CombinatorialClass.hasProd_ogf_pset`: the product form
  `PSET(A)(x) = ∏_{n ≥ 1} (1 + xⁿ)^{Aₙ}`.
* `TauCeti.CombinatorialClass.count_pset`: the number of sets of size `n` as a sum over the
  partitions of `n`.
* `TauCeti.CombinatorialClass.ogf_pset_mul_expand_two_ogf_mset`:
  Vallée's identity `PSET(A)(x) · MSET(A)(x²) = MSET(A)(x)`.
* `TauCeti.CombinatorialClass.ogf_pset`: the exponential form
  `PSET(A)(x) = exp (∑_{k ≥ 1} (-1)^{k-1} A(xᵏ)/k)`.

## References

* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Theorem I.1, p. 27, with the product form derived in (22), p. 28, and Vallée's identity, Note I.7,
  p. 30.

The definition and the statements of the two closed forms follow `pset`, `hasProd_ogf_pset` and
`ogf_pset_eq_exp` of B. Braams, `lean-COMB`, `COMB/GeneratingFunctions/Unlabelled.lean`
(<https://github.com/bjbraams/lean-COMB>).
-/

public section

open Finset PowerSeries
open scoped PowerSeries.WithPiTopology

universe u

namespace TauCeti

namespace CombinatorialClass

variable (A : CombinatorialClass.{u})

/-- The class `PSET(A)` of **finite sets** of objects of `A`; the size of a set is the sum of the
sizes of its elements. -/
@[expose] def pset : CombinatorialClass.{u} :=
  ⟨Finset A.Carrier, fun s => ∑ a ∈ s, A.size a⟩

/-- The size of a finite set is the sum of the sizes of its elements. -/
@[simp]
theorem size_pset (s : Finset A.Carrier) : A.pset.size s = ∑ a ∈ s, A.size a :=
  rfl

variable {A}

/-- `PSET(A)` has finite sizes when `A` does. Objects of size `0` are allowed, unlike for
`MSET(A)`. -/
theorem FiniteSizes.pset (hA : A.FiniteSizes) : A.pset.FiniteSizes := by
  refine (finiteSizes_iff _).2 fun n => ?_
  -- a set of size `n` consists of objects of size at most `n`
  have h : {s | A.pset.size s = n}.Finite := by
    refine (hA.finite_setOf_size_le n).toFinset.powerset.finite_toSet.subset fun s hs => ?_
    rw [mem_coe, mem_powerset]
    exact fun a ha => (Set.Finite.mem_toFinset _).2
      ((single_le_sum (fun _ _ => Nat.zero_le _) ha).trans_eq ((A.size_pset s).symm.trans hs))
  exact h.to_subtype

/-! ### The product form -/

/-- **The powerset construction, product over all sizes**: if `A` has finite sizes, then
`PSET(A)(x) = ∏_{n ≥ 0} (1 + xⁿ)^{Aₙ}`, the product converging coefficientwise. Each object of size
`0` contributes a factor `2`. -/
theorem hasProd_one_add_X_pow_pow_count (R : Type*) [CommSemiring R] [TopologicalSpace R]
    (hA : A.FiniteSizes) :
    HasProd (fun n : ℕ => (1 + X ^ n : R⟦X⟧) ^ A.count n) (A.pset.ogf R) := by
  have hsum : HasSum (fun s : Finset A.Carrier => ∏ a ∈ s, (X : R⟦X⟧) ^ A.size a)
      (A.pset.ogf R) := by
    simp only [prod_pow_eq_pow_sum, ← size_pset]
    exact hA.pset.hasSum_ogf R
  refine ((hasProd_one_add_of_hasSum_prod hsum).pow_natCard_fiber (g := A.size)
    (F := fun n => 1 + X ^ n) hA.finite_setOf_size_eq).congr_fun fun n => ?_
  -- the fiber of `A.size` over `n` is the set of objects of size `n`
  exact congrArg ((1 + X ^ n) ^ ·) (A.count_def n)

/-- **The powerset construction, product form** (Flajolet–Sedgewick, Theorem I.1): if `A` has
finite sizes and no object of size `0`, then `PSET(A)` has finite sizes and
`PSET(A)(x) = ∏_{n ≥ 1} (1 + xⁿ)^{Aₙ}` over every commutative semiring, the product converging
coefficientwise. -/
theorem hasProd_ogf_pset (R : Type*) [CommSemiring R] [TopologicalSpace R] (hA : A.FiniteSizes)
    (h0 : A.count 0 = 0) :
    A.pset.FiniteSizes ∧
      HasProd (fun n : ℕ => (1 + X ^ (n + 1) : R⟦X⟧) ^ A.count (n + 1)) (A.pset.ogf R) := by
  refine ⟨hA.pset, ((add_left_injective 1).hasProd_iff fun n hn => ?_).2
    (hasProd_one_add_X_pow_pow_count R hA)⟩
  obtain rfl : n = 0 := by
    by_contra h
    exact hn ⟨n - 1, Nat.sub_one_add_one h⟩
  rw [h0, pow_zero]

/-- **Counting sets**: if `A` has finite sizes and no object of size `0`, the number of sets of
size `n` is the sum over the partitions `p` of `n` of the products
`∏_i (Aᵢ choose (multiplicity of i in p))`. -/
theorem count_pset (hA : A.FiniteSizes) (h0 : A.count 0 = 0) (n : ℕ) :
    A.pset.count n =
      ∑ p : n.Partition, p.parts.toFinsupp.prod fun i c ↦ (A.count i).choose c := by
  have h := (Nat.Partition.hasProd_genFun fun i c ↦ ((A.count i).choose c : ℕ)).congr_fun fun i =>
    (Nat.Partition.one_add_genFunTerm_choose ℕ A.count i.succ_ne_zero).symm
  simpa using congrArg (coeff n) ((hasProd_ogf_pset ℕ hA h0).2.unique h)

/-! ### Sets and multisets -/

/-- **Vallée's identity** (Flajolet–Sedgewick, Note I.7): if `A` has finite sizes, then
`PSET(A)(x) · MSET(A)(x²) = MSET(A)(x)` over every commutative ring. Splitting off the objects of
odd multiplicity writes a multiset uniquely as a set plus twice a multiset. If `A` has an object of
size `0`, then every count of `MSET(A)` is `0`, and so are both sides. -/
theorem ogf_pset_mul_expand_two_ogf_mset (R : Type*) [CommRing R] (hA : A.FiniteSizes) :
    A.pset.ogf R * expand 2 two_ne_zero (A.mset.ogf R) = A.mset.ogf R := by
  rcases ne_or_eq (A.count 0) 0 with h0 | h0
  · obtain ⟨⟨a, ha⟩⟩ := (Nat.card_ne_zero.1 (A.count_def 0 ▸ h0)).1
    have hM : A.mset.ogf R = 0 := by
      ext n
      rw [coeff_ogf, count_mset_eq_zero_of_size_eq_zero ha, Nat.cast_zero, map_zero]
    rw [hM, map_zero, mul_zero]
  let _ : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  have hM := (hasProd_ogf_mset R hA h0).2
  refine ((hasProd_ogf_pset R hA h0).2.mul
    (hM.map (expand 2 two_ne_zero) (WithPiTopology.continuous_expand 2 two_ne_zero))).unique
    (hM.congr_fun fun n => ?_)
  have hv : (PowerSeries.mk fun m => if (n + 1) ∣ m then
      ((A.count (n + 1)).multichoose (m / (n + 1)) : R) else 0) =
        expand (n + 1) n.succ_ne_zero (↑(invOneSubPow R 1 ^ (A.count (n + 1) : ℤ)) : R⟦X⟧) := by
    ext m
    rw [coeff_mk, coeff_expand_invOneSubPow_zpow_natCast]
  rw [Function.comp_apply, hv]
  exact one_add_X_pow_pow_mul_expand_two_expand_invOneSubPow_zpow_natCast _ n.succ_ne_zero _

/-! ### The exponential form -/

/-- **The powerset construction, exponential form** (Flajolet–Sedgewick, Theorem I.1): over a
commutative `ℚ`-algebra, if `A` has finite sizes and no object of size `0`, then
`PSET(A)(x) = exp (∑_{k ≥ 1} (-1)^{k-1} A(xᵏ)/k)`. -/
theorem ogf_pset (R : Type*) [CommRing R] [Algebra ℚ R] (hA : A.FiniteSizes)
    (h0 : A.count 0 = 0) :
    A.pset.ogf R = (exp R).subst (signedPolyaExponent (A.ogf R)) := by
  have hP : HasSubst (polyaExponent (A.ogf R)) :=
    HasSubst.of_constantCoeff_zero' (constantCoeff_polyaExponent _)
  have hS : HasSubst (signedPolyaExponent (A.ogf R)) :=
    HasSubst.of_constantCoeff_zero' (constantCoeff_signedPolyaExponent _)
  have hE : HasSubst (expand 2 two_ne_zero (polyaExponent (A.ogf R))) :=
    HasSubst.of_constantCoeff_zero' (by simp)
  have h := ogf_pset_mul_expand_two_ogf_mset R hA
  have hexp : expand 2 two_ne_zero ((exp R).subst (polyaExponent (A.ogf R))) =
      (exp R).subst (expand 2 two_ne_zero (polyaExponent (A.ogf R))) :=
    expand_subst 2 two_ne_zero hP (exp R)
  rw [ogf_mset R hA h0, hexp] at h
  -- `exp S * exp (P(x²)) = exp P`, for the signed exponent `S` and Pólya's exponent `P`
  have h' := subst_exp_add hS hE
  rw [signedPolyaExponent_add_expand_two_polyaExponent] at h'
  have hu : IsUnit ((exp R).subst (expand 2 two_ne_zero (polyaExponent (A.ogf R)))) :=
    isUnit_iff_constantCoeff.2 (by rw [constantCoeff_subst_exp (by simp)]; exact isUnit_one)
  exact hu.mul_right_cancel (h.trans h')

end CombinatorialClass

end TauCeti
